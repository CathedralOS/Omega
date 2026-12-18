/*
 * Zero-dependency Rust 1:1 comparator for the Omega-Tensor pillar benchmarks.
 * Exposes three CLI subcommands:
 *   - `generate <ckpt> <tok>`: writes a deterministic synthetic `stories15M`-
 *     shaped Llama2 checkpoint (7-i32 header + bounded LCG FP32 weights +
 *     unit RMSNorm weights) and 32,000-entry tokenizer (`t00000`..`t31999`).
 *   - `decode <ckpt> <tok> <steps>`: runs greedy single-token transformer
 *     decoding (RMSNorm, RoPE, causal attention with KV cache, SwiGLU FFN,
 *     argmax) from BOS token 1 and writes the decoded token bytes to stdout.
 *   - `gemv <iters>`: runs one warmup pass plus `iters` timed 32,000x2,048
 *     FP32 matrix-vector multiplies and emits the TSV row
 *     `gemv_f32_32k_2k\t<total_bytes>\t<elapsed_ns>\t<rows>\t<checksum>`.
 */

/*
 * @Volatile: `run_gemv`'s fill formula and checksum must stay in sync with
 * `tools/bench/pillars/tensor/omega/main.omg`, and `generate_fixtures` /
 * `run_decode` must match `omega-tensor`'s checkpoint and tokenizer layout.
 */

use std::env;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::time::Instant;

const DIM: usize = 288;
const HIDDEN_DIM: usize = 768;
const N_LAYERS: usize = 6;
const N_HEADS: usize = 6;
const N_KV_HEADS: usize = 6;
const VOCAB_SIZE: usize = 32_000;
const SEQ_LEN: usize = 256;

fn generate_fixtures(ckpt_path: &str, tok_path: &str) -> Result<(), String> {
    // Checkpoint header: (288, 768, 6, 6, 6, 32000, 256) as 7 little-endian i32s.
    let f = File::create(ckpt_path).map_err(|e| format!("create {ckpt_path}: {e}"))?;
    let mut w = BufWriter::new(f);
    for &v in &[
        DIM as i32,
        HIDDEN_DIM as i32,
        N_LAYERS as i32,
        N_HEADS as i32,
        N_KV_HEADS as i32,
        VOCAB_SIZE as i32,
        SEQ_LEN as i32,
    ] {
        w.write_all(&v.to_le_bytes()).map_err(|e| e.to_string())?;
    }

    let write_lcg =
        |w: &mut BufWriter<File>, start: u64, count: u64, exp: u32| -> Result<(), String> {
            let mut buf = Vec::with_capacity(65536);
            for offset in 0..count {
                let i = start + offset;
                let raw = i.wrapping_mul(1_664_525).wrapping_add(1_013_904_223) as u32;
                // Keep only the sign and 23 mantissa bits from the LCG and force a fixed
                // IEEE-754 exponent so generated weights stay bounded and NaN/Inf-free.
                let bits = exp | (raw & 0x807f_ffff);
                buf.extend_from_slice(&bits.to_le_bytes());
                if buf.len() >= 65536 {
                    w.write_all(&buf).map_err(|e| e.to_string())?;
                    buf.clear();
                }
            }
            if !buf.is_empty() {
                w.write_all(&buf).map_err(|e| e.to_string())?;
            }
            Ok(())
        };

    let write_const = |w: &mut BufWriter<File>, count: usize, val: f32| -> Result<(), String> {
        let bytes = val.to_le_bytes();
        let mut buf = Vec::with_capacity(65536);
        for _ in 0..count {
            buf.extend_from_slice(&bytes);
            if buf.len() >= 65536 {
                w.write_all(&buf).map_err(|e| e.to_string())?;
                buf.clear();
            }
        }
        if !buf.is_empty() {
            w.write_all(&buf).map_err(|e| e.to_string())?;
        }
        Ok(())
    };

    // 1. token_embedding_table: 32000 * 288 = 9,216,000
    write_lcg(&mut w, 0, 288, 0x3c00_0000)?;
    write_lcg(&mut w, 288, 288, 0x3980_0000)?;
    write_lcg(&mut w, 576, 9_215_424, 0x3c00_0000)?;
    // 2. rms_att_weight: 6 * 288 = 1,728
    write_const(&mut w, N_LAYERS * DIM, 1.0f32)?;
    // 3..6. wq, wk, wv, wo: 4 * 6 * 288 * 288 = 1,990,656
    write_lcg(&mut w, 9_216_000, 1_990_656, 0x3980_0000)?;
    // 7. rms_ffn_weight: 6 * 288 = 1,728
    write_const(&mut w, N_LAYERS * DIM, 1.0f32)?;
    // 8..10. w1, w2, w3: 3 * 6 * 768 * 288 = 3,981,312
    write_lcg(&mut w, 11_206_656, 3_981_312, 0x3980_0000)?;
    // 11. rms_final_weight: 288
    write_const(&mut w, DIM, 1.0f32)?;
    // 12. freq_cis_real + freq_cis_imag: 2 * 256 * (48 / 2) = 12,288 zeros
    write_const(&mut w, 12_288, 0.0f32)?;
    w.flush().map_err(|e| e.to_string())?;

    // Tokenizer: max_token_length = 6, then 32000 entries of (score=0.0f32, len=6i32, b"t00000".."t31999").
    let tf = File::create(tok_path).map_err(|e| format!("create {tok_path}: {e}"))?;
    let mut tw = BufWriter::new(tf);
    tw.write_all(&6i32.to_le_bytes())
        .map_err(|e| e.to_string())?;
    for id in 0..VOCAB_SIZE {
        tw.write_all(&0.0f32.to_le_bytes())
            .map_err(|e| e.to_string())?;
        tw.write_all(&6i32.to_le_bytes())
            .map_err(|e| e.to_string())?;
        let piece = format!("t{id:05}");
        tw.write_all(piece.as_bytes()).map_err(|e| e.to_string())?;
    }
    tw.flush().map_err(|e| e.to_string())?;
    Ok(())
}

// Prevent inlining so `run_gemv` benchmarks the kernel boundary directly; four
// independent accumulators break the FP32 add latency chain inside each row.
#[inline(never)]
fn matmul(out: &mut [f32], x: &[f32], w: &[f32], n: usize, d: usize) {
    for i in 0..d {
        let row = &w[i * n..(i + 1) * n];
        let mut s0 = 0.0f32;
        let mut s1 = 0.0f32;
        let mut s2 = 0.0f32;
        let mut s3 = 0.0f32;
        let chunks = n / 4;
        for c in 0..chunks {
            let k = c * 4;
            s0 += row[k] * x[k];
            s1 += row[k + 1] * x[k + 1];
            s2 += row[k + 2] * x[k + 2];
            s3 += row[k + 3] * x[k + 3];
        }
        let mut val = (s0 + s1) + (s2 + s3);
        for k in (chunks * 4)..n {
            val += row[k] * x[k];
        }
        out[i] = val;
    }
}

fn rmsnorm(o: &mut [f32], x: &[f32], weight: &[f32]) {
    let mut ss = 0.0f32;
    for &v in x {
        ss += v * v;
    }
    ss /= x.len() as f32;
    ss += 1e-5f32;
    let inv = 1.0f32 / ss.sqrt();
    for i in 0..x.len() {
        o[i] = weight[i] * (inv * x[i]);
    }
}

fn softmax(x: &mut [f32]) {
    let mut max_val = x[0];
    for &v in &x[1..] {
        if v > max_val {
            max_val = v;
        }
    }
    let mut sum = 0.0f32;
    for v in x.iter_mut() {
        *v = (*v - max_val).exp();
        sum += *v;
    }
    let inv = 1.0f32 / sum;
    for v in x.iter_mut() {
        *v *= inv;
    }
}

fn run_decode(ckpt_path: &str, tok_path: &str, steps: usize) -> Result<(), String> {
    let ckpt_bytes = fs::read(ckpt_path).map_err(|e| format!("read {ckpt_path}: {e}"))?;
    if ckpt_bytes.len() < 28 || (ckpt_bytes.len() - 28) % 4 != 0 {
        return Err("invalid checkpoint size".to_owned());
    }
    let read_i32 = |off: usize| i32::from_le_bytes(ckpt_bytes[off..off + 4].try_into().unwrap());
    let dim = read_i32(0) as usize;
    let hidden_dim = read_i32(4) as usize;
    let n_layers = read_i32(8) as usize;
    let n_heads = read_i32(12) as usize;
    let n_kv_heads = read_i32(16) as usize;
    let vocab_raw = read_i32(20);
    let shared_weights = vocab_raw > 0;
    let vocab_size = vocab_raw.unsigned_abs() as usize;
    let seq_len = read_i32(24) as usize;
    let head_size = dim / n_heads;
    let kv_dim = (dim * n_kv_heads) / n_heads;
    let kv_mul = n_heads / n_kv_heads;

    let floats: Vec<f32> = ckpt_bytes[28..]
        .chunks_exact(4)
        .map(|c| f32::from_le_bytes(c.try_into().unwrap()))
        .collect();

    let mut off = 0usize;
    let take = |off: &mut usize, n: usize| -> &[f32] {
        let s = &floats[*off..*off + n];
        *off += n;
        s
    };
    let emb = take(&mut off, vocab_size * dim);
    let rms_att = take(&mut off, n_layers * dim);
    let wq = take(&mut off, n_layers * dim * (n_heads * head_size));
    let wk = take(&mut off, n_layers * dim * kv_dim);
    let wv = take(&mut off, n_layers * dim * kv_dim);
    let wo = take(&mut off, n_layers * (n_heads * head_size) * dim);
    let rms_ffn = take(&mut off, n_layers * dim);
    let w1 = take(&mut off, n_layers * dim * hidden_dim);
    let w2 = take(&mut off, n_layers * hidden_dim * dim);
    let w3 = take(&mut off, n_layers * dim * hidden_dim);
    let rms_final = take(&mut off, dim);
    let _freq = take(&mut off, seq_len * head_size);
    let wcls = if shared_weights {
        emb
    } else {
        take(&mut off, vocab_size * dim)
    };

    // Load tokenizer
    let tok_bytes = fs::read(tok_path).map_err(|e| format!("read {tok_path}: {e}"))?;
    let mut vocab = Vec::with_capacity(vocab_size);
    let mut toff = 4usize;
    for _ in 0..vocab_size {
        toff += 4; // score
        let len = i32::from_le_bytes(tok_bytes[toff..toff + 4].try_into().unwrap()) as usize;
        toff += 4;
        vocab.push(&tok_bytes[toff..toff + len]);
        toff += len;
    }

    let mut x = vec![0.0f32; dim];
    let mut xb = vec![0.0f32; dim];
    let mut xb2 = vec![0.0f32; dim];
    let mut hb = vec![0.0f32; hidden_dim];
    let mut hb2 = vec![0.0f32; hidden_dim];
    let mut q = vec![0.0f32; dim];
    let mut att = vec![0.0f32; n_heads * seq_len];
    let mut logits = vec![0.0f32; vocab_size];
    let mut key_cache = vec![0.0f32; n_layers * seq_len * kv_dim];
    let mut value_cache = vec![0.0f32; n_layers * seq_len * kv_dim];

    let mut token = 1usize; // BOS
    let mut out_bytes = Vec::with_capacity(steps * 8 + 1);

    for pos in 0..steps {
        x.copy_from_slice(&emb[token * dim..(token + 1) * dim]);
        for l in 0..n_layers {
            rmsnorm(&mut xb, &x, &rms_att[l * dim..(l + 1) * dim]);
            let loff = l * seq_len * kv_dim;
            let k_slice = &mut key_cache[loff + pos * kv_dim..loff + (pos + 1) * kv_dim];
            let v_slice = &mut value_cache[loff + pos * kv_dim..loff + (pos + 1) * kv_dim];
            matmul(
                &mut q,
                &xb,
                &wq[l * dim * dim..(l + 1) * dim * dim],
                dim,
                dim,
            );
            matmul(
                k_slice,
                &xb,
                &wk[l * dim * kv_dim..(l + 1) * dim * kv_dim],
                dim,
                kv_dim,
            );
            matmul(
                v_slice,
                &xb,
                &wv[l * dim * kv_dim..(l + 1) * dim * kv_dim],
                dim,
                kv_dim,
            );

            for i in (0..dim).step_by(2) {
                let head_dim = (i % head_size) as f32;
                let freq = 1.0f32 / 10000.0f32.powf(head_dim / head_size as f32);
                let val = pos as f32 * freq;
                let fcr = val.cos();
                let fci = val.sin();
                let v0 = q[i];
                let v1 = q[i + 1];
                q[i] = v0 * fcr - v1 * fci;
                q[i + 1] = v0 * fci + v1 * fcr;
                if i < kv_dim {
                    let k0 = k_slice[i];
                    let k1 = k_slice[i + 1];
                    k_slice[i] = k0 * fcr - k1 * fci;
                    k_slice[i + 1] = k0 * fci + k1 * fcr;
                }
            }

            let inv_scale = 1.0f32 / (head_size as f32).sqrt();
            for h in 0..n_heads {
                let qh = &q[h * head_size..(h + 1) * head_size];
                let atth = &mut att[h * seq_len..h * seq_len + pos + 1];
                let kvh = (h / kv_mul) * head_size;
                for t in 0..=pos {
                    let kh =
                        &key_cache[loff + t * kv_dim + kvh..loff + t * kv_dim + kvh + head_size];
                    let mut score = 0.0f32;
                    for i in 0..head_size {
                        score += qh[i] * kh[i];
                    }
                    atth[t] = score * inv_scale;
                }
                softmax(atth);
                let xbh = &mut xb[h * head_size..(h + 1) * head_size];
                xbh.fill(0.0);
                for t in 0..=pos {
                    let vh =
                        &value_cache[loff + t * kv_dim + kvh..loff + t * kv_dim + kvh + head_size];
                    let a = atth[t];
                    for i in 0..head_size {
                        xbh[i] += a * vh[i];
                    }
                }
            }

            matmul(
                &mut xb2,
                &xb,
                &wo[l * dim * dim..(l + 1) * dim * dim],
                dim,
                dim,
            );
            for i in 0..dim {
                x[i] += xb2[i];
            }

            rmsnorm(&mut xb, &x, &rms_ffn[l * dim..(l + 1) * dim]);
            matmul(
                &mut hb,
                &xb,
                &w1[l * dim * hidden_dim..(l + 1) * dim * hidden_dim],
                dim,
                hidden_dim,
            );
            matmul(
                &mut hb2,
                &xb,
                &w3[l * dim * hidden_dim..(l + 1) * dim * hidden_dim],
                dim,
                hidden_dim,
            );
            for i in 0..hidden_dim {
                let v = hb[i];
                hb[i] = (v / (1.0f32 + (-v).exp())) * hb2[i];
            }
            matmul(
                &mut xb,
                &hb,
                &w2[l * hidden_dim * dim..(l + 1) * hidden_dim * dim],
                hidden_dim,
                dim,
            );
            for i in 0..dim {
                x[i] += xb[i];
            }
        }

        rmsnorm(&mut xb, &x, rms_final);
        x.copy_from_slice(&xb);
        matmul(&mut logits, &x, wcls, dim, vocab_size);

        let mut best_idx = 0usize;
        let mut best_val = logits[0];
        for (idx, &v) in logits.iter().enumerate().skip(1) {
            if v > best_val {
                best_val = v;
                best_idx = idx;
            }
        }
        if best_idx == 1 {
            break;
        }
        out_bytes.extend_from_slice(vocab[best_idx]);
        token = best_idx;
    }
    out_bytes.push(b'\n');
    std::io::stdout()
        .write_all(&out_bytes)
        .map_err(|e| e.to_string())?;
    Ok(())
}

fn run_gemv(iters: usize) {
    const ROWS: usize = 32_000;
    const COLS: usize = 2_048;
    const ELEMENTS: usize = ROWS * COLS;
    let mut weights = vec![0.0f32; ELEMENTS];
    let mut x = vec![0.0f32; COLS];
    let mut out = vec![0.0f32; ROWS];
    for (i, slot) in weights.iter_mut().enumerate() {
        let code = ((i * 37 + (i / 32) * 13) % 149) as i32 - 74;
        *slot = (code as f32) / 512.0f32;
    }
    for (i, slot) in x.iter_mut().enumerate() {
        let code = ((i * 37 + (i / 32) * 13) % 149) as i32 - 74;
        *slot = (code as f32) / 512.0f32;
    }
    // 1 warmup
    matmul(&mut out, &x, &weights, COLS, ROWS);
    let t0 = Instant::now();
    for _ in 0..iters {
        matmul(&mut out, &x, &weights, COLS, ROWS);
        std::hint::black_box(&out);
    }
    let dt_ns = t0.elapsed().as_nanos() as u64;
    let sum: f32 = out.iter().copied().sum();
    let ck = (sum.abs() * 100.0f32 + 0.5f32) as u64;
    let total_bytes = (ELEMENTS * 4) as u64 * (iters as u64);
    println!("gemv_f32_32k_2k\t{total_bytes}\t{dt_ns}\t{ROWS}\t{ck}");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: tensor_bench_rust <generate|decode|gemv> ...");
        std::process::exit(2);
    }
    let res = match args[1].as_str() {
        "generate" if args.len() == 4 => generate_fixtures(&args[2], &args[3]),
        "decode" if args.len() == 5 => {
            let steps: usize = args[4].parse().unwrap_or(64);
            run_decode(&args[2], &args[3], steps)
        }
        "gemv" if args.len() == 3 => {
            let iters: usize = args[2].parse().unwrap_or(5);
            run_gemv(iters);
            Ok(())
        }
        _ => Err("invalid arguments".to_owned()),
    };
    if let Err(e) = res {
        eprintln!("tensor_bench_rust error: {e}");
        std::process::exit(1);
    }
}
