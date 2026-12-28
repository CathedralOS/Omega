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

fn generate_fixtures(checkpoint_path: &str, tokenizer_path: &str) -> Result<(), String> {
    // Checkpoint header: (288, 768, 6, 6, 6, 32000, 256) as 7 little-endian i32s.
    let checkpoint_file = File::create(checkpoint_path)
        .map_err(|error| format!("create {checkpoint_path}: {error}"))?;
    let mut checkpoint_writer = BufWriter::new(checkpoint_file);
    for &header_field in &[
        DIM as i32,
        HIDDEN_DIM as i32,
        N_LAYERS as i32,
        N_HEADS as i32,
        N_KV_HEADS as i32,
        VOCAB_SIZE as i32,
        SEQ_LEN as i32,
    ] {
        checkpoint_writer
            .write_all(&header_field.to_le_bytes())
            .map_err(|error| error.to_string())?;
    }

    let write_random_weights = |writer: &mut BufWriter<File>,
                                start: u64,
                                count: u64,
                                exponent_bits: u32|
     -> Result<(), String> {
        let mut write_buffer = Vec::with_capacity(65536);
        for offset in 0..count {
            let weight_index = start + offset;
            let raw = weight_index
                .wrapping_mul(1_664_525)
                .wrapping_add(1_013_904_223) as u32;
            // Keep only the sign and 23 mantissa bits from the LCG and force a fixed
            // IEEE-754 exponent so generated weights stay bounded and NaN/Inf-free.
            let bits = exponent_bits | (raw & 0x807f_ffff);
            write_buffer.extend_from_slice(&bits.to_le_bytes());
            if write_buffer.len() >= 65536 {
                writer
                    .write_all(&write_buffer)
                    .map_err(|error| error.to_string())?;
                write_buffer.clear();
            }
        }
        if !write_buffer.is_empty() {
            writer
                .write_all(&write_buffer)
                .map_err(|error| error.to_string())?;
        }
        Ok(())
    };

    let write_constant =
        |writer: &mut BufWriter<File>, count: usize, constant_value: f32| -> Result<(), String> {
            let bytes = constant_value.to_le_bytes();
            let mut write_buffer = Vec::with_capacity(65536);
            for _ in 0..count {
                write_buffer.extend_from_slice(&bytes);
                if write_buffer.len() >= 65536 {
                    writer
                        .write_all(&write_buffer)
                        .map_err(|error| error.to_string())?;
                    write_buffer.clear();
                }
            }
            if !write_buffer.is_empty() {
                writer
                    .write_all(&write_buffer)
                    .map_err(|error| error.to_string())?;
            }
            Ok(())
        };

    // 1. token_embedding_table: 32000 * 288 = 9,216,000
    write_random_weights(&mut checkpoint_writer, 0, 288, 0x3c00_0000)?;
    write_random_weights(&mut checkpoint_writer, 288, 288, 0x3980_0000)?;
    write_random_weights(&mut checkpoint_writer, 576, 9_215_424, 0x3c00_0000)?;
    // 2. rms_att_weight: 6 * 288 = 1,728
    write_constant(&mut checkpoint_writer, N_LAYERS * DIM, 1.0f32)?;
    // 3..6. wq, wk, wv, wo: 4 * 6 * 288 * 288 = 1,990,656
    write_random_weights(&mut checkpoint_writer, 9_216_000, 1_990_656, 0x3980_0000)?;
    // 7. rms_ffn_weight: 6 * 288 = 1,728
    write_constant(&mut checkpoint_writer, N_LAYERS * DIM, 1.0f32)?;
    // 8..10. w1, w2, w3: 3 * 6 * 768 * 288 = 3,981,312
    write_random_weights(&mut checkpoint_writer, 11_206_656, 3_981_312, 0x3980_0000)?;
    // 11. rms_final_weight: 288
    write_constant(&mut checkpoint_writer, DIM, 1.0f32)?;
    // 12. freq_cis_real + freq_cis_imag: 2 * 256 * (48 / 2) = 12,288 zeros
    write_constant(&mut checkpoint_writer, 12_288, 0.0f32)?;
    checkpoint_writer
        .flush()
        .map_err(|error| error.to_string())?;

    // Tokenizer: max_token_length = 6, then 32000 entries of (score=0.0f32, len=6i32, b"t00000".."t31999").
    let tokenizer_file = File::create(tokenizer_path)
        .map_err(|error| format!("create {tokenizer_path}: {error}"))?;
    let mut tokenizer_writer = BufWriter::new(tokenizer_file);
    tokenizer_writer
        .write_all(&6i32.to_le_bytes())
        .map_err(|error| error.to_string())?;
    for token_id in 0..VOCAB_SIZE {
        tokenizer_writer
            .write_all(&0.0f32.to_le_bytes())
            .map_err(|error| error.to_string())?;
        tokenizer_writer
            .write_all(&6i32.to_le_bytes())
            .map_err(|error| error.to_string())?;
        let piece = format!("t{token_id:05}");
        tokenizer_writer
            .write_all(piece.as_bytes())
            .map_err(|error| error.to_string())?;
    }
    tokenizer_writer
        .flush()
        .map_err(|error| error.to_string())?;
    Ok(())
}

// Prevent inlining so `run_gemv` benchmarks the kernel boundary directly; four
// independent accumulators break the FP32 add latency chain inside each row.
#[inline(never)]
fn matmul(
    output: &mut [f32],
    input: &[f32],
    weights: &[f32],
    column_count: usize,
    row_count: usize,
) {
    for row_index in 0..row_count {
        let row = &weights[row_index * column_count..(row_index + 1) * column_count];
        let mut lane_sum_0 = 0.0f32;
        let mut lane_sum_1 = 0.0f32;
        let mut lane_sum_2 = 0.0f32;
        let mut lane_sum_3 = 0.0f32;
        let chunk_count = column_count / 4;
        for chunk_index in 0..chunk_count {
            let column_index = chunk_index * 4;
            lane_sum_0 += row[column_index] * input[column_index];
            lane_sum_1 += row[column_index + 1] * input[column_index + 1];
            lane_sum_2 += row[column_index + 2] * input[column_index + 2];
            lane_sum_3 += row[column_index + 3] * input[column_index + 3];
        }
        let mut dot_product = (lane_sum_0 + lane_sum_1) + (lane_sum_2 + lane_sum_3);
        for column_index in (chunk_count * 4)..column_count {
            dot_product += row[column_index] * input[column_index];
        }
        output[row_index] = dot_product;
    }
}

fn rmsnorm(output: &mut [f32], input: &[f32], weight: &[f32]) {
    let mut mean_square = 0.0f32;
    for &component in input {
        mean_square += component * component;
    }
    mean_square /= input.len() as f32;
    mean_square += 1e-5f32;
    let inverse_rms = 1.0f32 / mean_square.sqrt();
    for component_index in 0..input.len() {
        output[component_index] = weight[component_index] * (inverse_rms * input[component_index]);
    }
}

fn softmax(scores: &mut [f32]) {
    let mut maximum_score = scores[0];
    for &score in &scores[1..] {
        if score > maximum_score {
            maximum_score = score;
        }
    }
    let mut sum = 0.0f32;
    for score in scores.iter_mut() {
        *score = (*score - maximum_score).exp();
        sum += *score;
    }
    let inverse_sum = 1.0f32 / sum;
    for score in scores.iter_mut() {
        *score *= inverse_sum;
    }
}

fn run_decode(checkpoint_path: &str, tokenizer_path: &str, steps: usize) -> Result<(), String> {
    let checkpoint_bytes =
        fs::read(checkpoint_path).map_err(|error| format!("read {checkpoint_path}: {error}"))?;
    if checkpoint_bytes.len() < 28 || (checkpoint_bytes.len() - 28) % 4 != 0 {
        return Err("invalid checkpoint size".to_owned());
    }
    let read_i32 = |byte_offset: usize| {
        i32::from_le_bytes(
            checkpoint_bytes[byte_offset..byte_offset + 4]
                .try_into()
                .unwrap(),
        )
    };
    let model_width = read_i32(0) as usize;
    let hidden_width = read_i32(4) as usize;
    let layer_count = read_i32(8) as usize;
    let head_count = read_i32(12) as usize;
    let key_value_head_count = read_i32(16) as usize;
    let signed_vocabulary_size = read_i32(20);
    let shared_weights = signed_vocabulary_size > 0;
    let vocabulary_size = signed_vocabulary_size.unsigned_abs() as usize;
    let sequence_length = read_i32(24) as usize;
    let head_size = model_width / head_count;
    let key_value_width = (model_width * key_value_head_count) / head_count;
    let heads_per_key_value = head_count / key_value_head_count;

    let floats: Vec<f32> = checkpoint_bytes[28..]
        .chunks_exact(4)
        .map(|float_bytes| f32::from_le_bytes(float_bytes.try_into().unwrap()))
        .collect();

    let mut weight_offset = 0usize;
    let take = |weight_offset: &mut usize, weight_count: usize| -> &[f32] {
        let weights = &floats[*weight_offset..*weight_offset + weight_count];
        *weight_offset += weight_count;
        weights
    };
    let embeddings = take(&mut weight_offset, vocabulary_size * model_width);
    let attention_norm_weights = take(&mut weight_offset, layer_count * model_width);
    let query_weights = take(
        &mut weight_offset,
        layer_count * model_width * (head_count * head_size),
    );
    let key_weights = take(
        &mut weight_offset,
        layer_count * model_width * key_value_width,
    );
    let value_weights = take(
        &mut weight_offset,
        layer_count * model_width * key_value_width,
    );
    let output_weights = take(
        &mut weight_offset,
        layer_count * (head_count * head_size) * model_width,
    );
    let feed_forward_norm_weights = take(&mut weight_offset, layer_count * model_width);
    let gate_weights = take(&mut weight_offset, layer_count * model_width * hidden_width);
    let projection_weights = take(&mut weight_offset, layer_count * hidden_width * model_width);
    let up_weights = take(&mut weight_offset, layer_count * model_width * hidden_width);
    let final_norm_weights = take(&mut weight_offset, model_width);
    let _rotary_frequencies = take(&mut weight_offset, sequence_length * head_size);
    let classifier_weights = if shared_weights {
        embeddings
    } else {
        take(&mut weight_offset, vocabulary_size * model_width)
    };

    // Load tokenizer
    let tokenizer_bytes =
        fs::read(tokenizer_path).map_err(|error| format!("read {tokenizer_path}: {error}"))?;
    let mut vocabulary = Vec::with_capacity(vocabulary_size);
    let mut tokenizer_offset = 4usize;
    for _ in 0..vocabulary_size {
        tokenizer_offset += 4; // score
        let piece_length = i32::from_le_bytes(
            tokenizer_bytes[tokenizer_offset..tokenizer_offset + 4]
                .try_into()
                .unwrap(),
        ) as usize;
        tokenizer_offset += 4;
        vocabulary.push(&tokenizer_bytes[tokenizer_offset..tokenizer_offset + piece_length]);
        tokenizer_offset += piece_length;
    }

    let mut activations = vec![0.0f32; model_width];
    let mut working_vector = vec![0.0f32; model_width];
    let mut attention_output = vec![0.0f32; model_width];
    let mut gate_values = vec![0.0f32; hidden_width];
    let mut up_values = vec![0.0f32; hidden_width];
    let mut queries = vec![0.0f32; model_width];
    let mut attention_scores = vec![0.0f32; head_count * sequence_length];
    let mut logits = vec![0.0f32; vocabulary_size];
    let mut key_cache = vec![0.0f32; layer_count * sequence_length * key_value_width];
    let mut value_cache = vec![0.0f32; layer_count * sequence_length * key_value_width];

    let mut token = 1usize; // BOS
    let mut output_bytes = Vec::with_capacity(steps * 8 + 1);

    for position in 0..steps {
        activations.copy_from_slice(&embeddings[token * model_width..(token + 1) * model_width]);
        for layer_index in 0..layer_count {
            rmsnorm(
                &mut working_vector,
                &activations,
                &attention_norm_weights[layer_index * model_width..(layer_index + 1) * model_width],
            );
            let layer_offset = layer_index * sequence_length * key_value_width;
            let current_keys = &mut key_cache[layer_offset + position * key_value_width
                ..layer_offset + (position + 1) * key_value_width];
            let current_values = &mut value_cache[layer_offset + position * key_value_width
                ..layer_offset + (position + 1) * key_value_width];
            matmul(
                &mut queries,
                &working_vector,
                &query_weights[layer_index * model_width * model_width
                    ..(layer_index + 1) * model_width * model_width],
                model_width,
                model_width,
            );
            matmul(
                current_keys,
                &working_vector,
                &key_weights[layer_index * model_width * key_value_width
                    ..(layer_index + 1) * model_width * key_value_width],
                model_width,
                key_value_width,
            );
            matmul(
                current_values,
                &working_vector,
                &value_weights[layer_index * model_width * key_value_width
                    ..(layer_index + 1) * model_width * key_value_width],
                model_width,
                key_value_width,
            );

            for component_index in (0..model_width).step_by(2) {
                let head_component = (component_index % head_size) as f32;
                let frequency = 1.0f32 / 10000.0f32.powf(head_component / head_size as f32);
                let angle = position as f32 * frequency;
                let cosine = angle.cos();
                let sine = angle.sin();
                let query_even = queries[component_index];
                let query_odd = queries[component_index + 1];
                queries[component_index] = query_even * cosine - query_odd * sine;
                queries[component_index + 1] = query_even * sine + query_odd * cosine;
                if component_index < key_value_width {
                    let key_even = current_keys[component_index];
                    let key_odd = current_keys[component_index + 1];
                    current_keys[component_index] = key_even * cosine - key_odd * sine;
                    current_keys[component_index + 1] = key_even * sine + key_odd * cosine;
                }
            }

            let inverse_scale = 1.0f32 / (head_size as f32).sqrt();
            for head_index in 0..head_count {
                let query_head = &queries[head_index * head_size..(head_index + 1) * head_size];
                let head_scores = &mut attention_scores
                    [head_index * sequence_length..head_index * sequence_length + position + 1];
                let key_value_offset = (head_index / heads_per_key_value) * head_size;
                for context_position in 0..=position {
                    let key_head = &key_cache[layer_offset
                        + context_position * key_value_width
                        + key_value_offset
                        ..layer_offset
                            + context_position * key_value_width
                            + key_value_offset
                            + head_size];
                    let mut score = 0.0f32;
                    for component_index in 0..head_size {
                        score += query_head[component_index] * key_head[component_index];
                    }
                    head_scores[context_position] = score * inverse_scale;
                }
                softmax(head_scores);
                let head_output =
                    &mut working_vector[head_index * head_size..(head_index + 1) * head_size];
                head_output.fill(0.0);
                for context_position in 0..=position {
                    let value_head = &value_cache[layer_offset
                        + context_position * key_value_width
                        + key_value_offset
                        ..layer_offset
                            + context_position * key_value_width
                            + key_value_offset
                            + head_size];
                    let attention_weight = head_scores[context_position];
                    for component_index in 0..head_size {
                        head_output[component_index] +=
                            attention_weight * value_head[component_index];
                    }
                }
            }

            matmul(
                &mut attention_output,
                &working_vector,
                &output_weights[layer_index * model_width * model_width
                    ..(layer_index + 1) * model_width * model_width],
                model_width,
                model_width,
            );
            for component_index in 0..model_width {
                activations[component_index] += attention_output[component_index];
            }

            rmsnorm(
                &mut working_vector,
                &activations,
                &feed_forward_norm_weights
                    [layer_index * model_width..(layer_index + 1) * model_width],
            );
            matmul(
                &mut gate_values,
                &working_vector,
                &gate_weights[layer_index * model_width * hidden_width
                    ..(layer_index + 1) * model_width * hidden_width],
                model_width,
                hidden_width,
            );
            matmul(
                &mut up_values,
                &working_vector,
                &up_weights[layer_index * model_width * hidden_width
                    ..(layer_index + 1) * model_width * hidden_width],
                model_width,
                hidden_width,
            );
            for component_index in 0..hidden_width {
                let gate_value = gate_values[component_index];
                gate_values[component_index] =
                    (gate_value / (1.0f32 + (-gate_value).exp())) * up_values[component_index];
            }
            matmul(
                &mut working_vector,
                &gate_values,
                &projection_weights[layer_index * hidden_width * model_width
                    ..(layer_index + 1) * hidden_width * model_width],
                hidden_width,
                model_width,
            );
            for component_index in 0..model_width {
                activations[component_index] += working_vector[component_index];
            }
        }

        rmsnorm(&mut working_vector, &activations, final_norm_weights);
        activations.copy_from_slice(&working_vector);
        matmul(
            &mut logits,
            &activations,
            classifier_weights,
            model_width,
            vocabulary_size,
        );

        let mut best_token = 0usize;
        let mut best_logit = logits[0];
        for (token_index, &logit) in logits.iter().enumerate().skip(1) {
            if logit > best_logit {
                best_logit = logit;
                best_token = token_index;
            }
        }
        if best_token == 1 {
            break;
        }
        output_bytes.extend_from_slice(vocabulary[best_token]);
        token = best_token;
    }
    output_bytes.push(b'\n');
    std::io::stdout()
        .write_all(&output_bytes)
        .map_err(|error| error.to_string())?;
    Ok(())
}

fn run_gemv(iterations: usize) {
    const ROWS: usize = 32_000;
    const COLS: usize = 2_048;
    const ELEMENTS: usize = ROWS * COLS;
    let mut weights = vec![0.0f32; ELEMENTS];
    let mut input = vec![0.0f32; COLS];
    let mut output = vec![0.0f32; ROWS];
    for (weight_index, slot) in weights.iter_mut().enumerate() {
        let code = ((weight_index * 37 + (weight_index / 32) * 13) % 149) as i32 - 74;
        *slot = (code as f32) / 512.0f32;
    }
    for (input_index, slot) in input.iter_mut().enumerate() {
        let code = ((input_index * 37 + (input_index / 32) * 13) % 149) as i32 - 74;
        *slot = (code as f32) / 512.0f32;
    }
    // 1 warmup
    matmul(&mut output, &input, &weights, COLS, ROWS);
    let started = Instant::now();
    for _ in 0..iterations {
        matmul(&mut output, &input, &weights, COLS, ROWS);
        std::hint::black_box(&output);
    }
    let elapsed_ns = started.elapsed().as_nanos() as u64;
    let sum: f32 = output.iter().copied().sum();
    let checksum = (sum.abs() * 100.0f32 + 0.5f32) as u64;
    let total_bytes = (ELEMENTS * 4) as u64 * (iterations as u64);
    println!("gemv_f32_32k_2k\t{total_bytes}\t{elapsed_ns}\t{ROWS}\t{checksum}");
}

fn main() {
    let arguments: Vec<String> = env::args().collect();
    if arguments.len() < 2 {
        eprintln!("usage: tensor_bench_rust <generate|decode|gemv> ...");
        std::process::exit(2);
    }
    let result = match arguments[1].as_str() {
        "generate" if arguments.len() == 4 => generate_fixtures(&arguments[2], &arguments[3]),
        "decode" if arguments.len() == 5 => {
            let steps: usize = arguments[4].parse().unwrap_or(64);
            run_decode(&arguments[2], &arguments[3], steps)
        }
        "gemv" if arguments.len() == 3 => {
            let iterations: usize = arguments[2].parse().unwrap_or(5);
            run_gemv(iterations);
            Ok(())
        }
        _ => Err("invalid arguments".to_owned()),
    };
    if let Err(error) = result {
        eprintln!("tensor_bench_rust error: {error}");
        std::process::exit(1);
    }
}
