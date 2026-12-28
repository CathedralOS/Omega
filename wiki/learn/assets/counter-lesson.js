(() => {
const host=document.querySelector('[data-omega-counter-lesson]');
if(!host)return;
const shadow=host.attachShadow({mode:'open'});
shadow.innerHTML="<style>\n:root{color-scheme:light;--ink:#271d39;--paper:#fffaf7;--plum:#39264c;--muted:#5c4a69;--peach:#ffcfaf;--lilac:#e9e2ff;--green:#a4dfc9}*{box-sizing:border-box}body{margin:0;font:16px/1.55 system-ui;color:var(--ink);background:#f8f1f8}header{background:var(--plum);color:#fff7f2;padding:22px max(5vw,18px);display:flex;justify-content:space-between;align-items:center;gap:15px;flex-wrap:wrap}header span{font-size:14px;color:#f3d3ef}header strong{font-size:21px}a{color:#53337a;text-underline-offset:.16em}header a{color:#ffe2d7}main{max-width:1110px;margin:auto;padding:26px 20px 60px}.controls{display:flex;gap:10px;align-items:center;flex-wrap:wrap}label,.eyebrow{font-weight:750;color:var(--muted);font-size:14px}.eyebrow{letter-spacing:.08em;text-transform:uppercase;margin:25px 0 4px}h1{font-size:clamp(2rem,5vw,4rem);line-height:1.04;margin:0 0 12px;letter-spacing:-.05em}h2{margin:0;font-size:clamp(1.4rem,3vw,2.1rem);line-height:1.16}.lead{font-size:clamp(1.05rem,2vw,1.22rem);max-width:66ch;margin:0 0 24px}button,select{font:inherit;border:1px solid #826e92;background:var(--paper);color:var(--ink);padding:7px 13px;border-radius:9px;cursor:pointer;max-width:100%}button:focus-visible,select:focus-visible,a:focus-visible{outline:3px solid #7048a1;outline-offset:3px}button[aria-pressed=true]{background:var(--plum);border-color:var(--plum);color:white}button:disabled{opacity:.52;cursor:not-allowed}.board{background:var(--paper);border:1px solid #ddc9df;border-radius:18px;overflow:hidden;box-shadow:0 8px 26px #43274712}.strips{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;padding:12px;background:#ede1f4}.strips button{min-height:54px}.strips button:before{content:attr(data-num);font-weight:750;margin-right:6px}.stage{padding:clamp(15px,4vw,30px);display:grid;grid-template-columns:1fr 1fr;align-items:center;gap:24px;min-height:235px}.stage p{font-size:1.08rem;margin:.65em 0 0}.scene{border-radius:14px;min-height:170px;padding:20px;display:flex;align-items:center;justify-content:center;flex-wrap:wrap;gap:10px;background:linear-gradient(138deg,#ffd0ad 0 39%,#f5d2ca 39% 45%,#ded2ff 45%);color:#382849}.tile{padding:12px 10px;min-width:74px;text-align:center;background:#fff9ee;border:1px solid #715f80;border-radius:10px;box-shadow:3px 4px 0 #77628c45}.tile b{display:block;font-size:1.35rem}.tile.active{background:var(--green);border:2px solid #2e6758}.tile.inactive{background:#e8deee}.animate{animation:arrive .35s ease-out}@keyframes arrive{from{opacity:.4;transform:translateY(6px)}to{opacity:1;transform:none}}@media(prefers-reduced-motion:reduce){*,*::before,*::after{animation:none!important}}.tools{border-top:1px solid #ddc9df;padding:14px 18px;display:flex;gap:10px;flex-wrap:wrap;align-items:center}.art{margin:24px 0;background:#ecdef1;border-radius:14px;overflow:hidden}.art img{display:block;width:100%;height:auto}.art figcaption{padding:10px 15px;color:var(--muted)}pre{white-space:pre-wrap;overflow-wrap:anywhere;padding:16px;background:#2d233a;color:#fff1e6;border-radius:12px}footer{margin-top:23px;color:var(--muted)}@media(max-width:640px){.stage{grid-template-columns:1fr;gap:18px}.strips{grid-template-columns:1fr}.strips button{text-align:left;min-height:auto}.scene{min-height:125px}}\n.motion{margin:0 0 26px;background:#362747;border-radius:16px;overflow:hidden;box-shadow:0 10px 28px #43274723}.motion img{width:min(100%,720px);margin:auto;display:block}.motion figcaption{color:#fff0e8;display:flex;justify-content:space-between;gap:10px;align-items:center;padding:9px 15px;font-size:14px}.motion button{font-size:14px;padding:4px 9px}.counter[hidden],#counterResults[hidden]{display:none}.counter{border:1px solid #d4bddb;border-radius:20px;background:#fffaf7;overflow:hidden;margin:0 0 30px;box-shadow:0 8px 24px #39264c15}.counter-head{padding:20px 25px;background:linear-gradient(100deg,#ffd0ae,#e4d6ff);display:flex;justify-content:space-between;align-items:start;gap:14px;flex-wrap:wrap}.counter-head p{margin:6px 0 0}.counter-grid{display:grid;grid-template-columns:1.1fr 1fr;gap:0}.counter-code{margin:0;border-radius:0;white-space:pre;overflow:auto;padding:16px 0;background:#30243d;color:#f9f0e6;font:clamp(11px,1.36vw,15px)/1.48 ui-monospace,monospace}.counter-code span{display:block;padding:0 13px;border-left:3px solid transparent;min-height:1.48em}.counter-code .current{color:#fff;border-color:#ffbb8a;background:#6b4b76;font-weight:700}.counter-state{padding:22px;background:#fff8f4}.counter-meta{display:flex;justify-content:space-between;gap:8px;align-items:center;flex-wrap:wrap}.counter-pill{background:#e9def9;border-radius:999px;padding:4px 8px;font-size:14px;font-weight:700}.counter-state h3{font-size:1.45rem;line-height:1.15;margin:14px 0 4px}.counter-state p{margin:6px 0 12px}.counter-dials{display:grid;grid-template-columns:1fr 1fr;gap:9px}.counter-dials div{background:#f1e7fc;padding:8px 12px;border-radius:9px}.counter-dials strong{display:block;font-size:1.6rem}.counter-seats{display:grid;grid-template-columns:repeat(3,1fr);gap:6px;margin:10px 0}.counter-seat{text-align:center;padding:9px 4px;border:1px dashed #9d84a4;border-radius:8px}.counter-seat.occupied{background:#bce7d4;border:1px solid #4f7d6b}.counter-seat.new-rider{animation:ride .65s ease-out}@keyframes ride{from{transform:translateY(-12px);opacity:.3}to{transform:translateY(0);opacity:1}}#counterCheck{font:750 17px ui-monospace,monospace;margin:12px 0 0}#counterResults{display:grid;gap:4px;padding:8px 10px;background:#ffdfca;border-radius:8px}.counter-caption{border-top:1px solid #ddc9df;padding:12px 25px;font-size:.94rem;color:#5c4a69}.chapter-story{margin:18px 0}.chapter-story summary{cursor:pointer;font-weight:700;color:#53337a}.chapter-story[hidden]{display:none}@media(max-width:760px){.counter-grid{grid-template-columns:1fr}.counter-code{font-size:12px;line-height:1.27}.counter-code span{min-height:1.27em}.counter-state{padding:15px}.counter-head{padding:15px}.counter-head p{margin:3px 0}.counter-caption{padding:10px 15px}}.stategraph{margin:12px auto 16px;width:min(calc(100% - 26px),760px)}.stategraph svg{display:block;width:100%;height:auto;overflow:visible}.stategraph figcaption{text-align:center;color:#544360;font-size:.94rem;padding:5px}.gEdge{fill:none;stroke:#816791;stroke-width:3;transition:stroke .4s ease-out,stroke-width .4s ease-out}.gEdge.hot{stroke:#176753;stroke-width:5}.gEdge.warm{stroke:#984b16;stroke-width:5}.gNode rect{fill:#fff9f3;stroke:#95789f;stroke-width:2;transition:fill .55s ease-out,stroke .55s ease-out}.gNode text{font:700 21px system-ui,sans-serif;fill:#2e203e}.gNode text.gSub{font:650 16px system-ui,sans-serif}.gNode.true-result rect{fill:#e3f3e9}.gNode.false-result rect{fill:#ffe9d1}.gNode.hot rect{fill:#b8e5ce;stroke:#176753}.gNode.warm rect{fill:#ffd3a1;stroke:#984b16}.gLabel text{fill:#503854;font:750 16px system-ui,sans-serif;letter-spacing:.02em}@media(prefers-reduced-motion:reduce){.gNode rect,.gEdge{transition:none}}[hidden]{display:none!important}body{background:#fbf7fa}header{padding:10px max(calc((100vw - 1120px)/2),16px);gap:12px}header strong{font-size:20px}header .controls{gap:10px}header label{position:absolute;clip-path:inset(50%)}header select{font-size:14px;padding:5px 8px}header a{font-size:14px}main{max-width:1160px;padding:18px 16px 30px}.counter{box-shadow:none;margin:0}.counter-head{padding:10px 15px;align-items:center;background:#f1e6fa}.counter-head h1{margin:0;font-size:24px;letter-spacing:-.025em}.counter-head button{font-size:14px;padding:5px 10px}.counter-grid{grid-template-columns:minmax(0,1fr) minmax(0,1.12fr);align-items:stretch}.counter-code{font-size:clamp(11px,1.35vw,15px);padding:16px 0;overflow:auto}.counter-state{padding:10px;display:flex;flex-direction:column;justify-content:center}.stategraph{margin:0;width:100%}.counter-note{padding:8px 7px 3px}.counter-note h2{font-size:1rem}.counter-note p{font-size:.95rem;margin:4px 0 0;max-width:56ch}@media(max-width:720px){header{padding:8px 10px}header .controls{flex-wrap:nowrap}header select{max-width:min(57vw,290px)}main{padding:8px}.counter-grid{grid-template-columns:minmax(0,1fr)}.counter-state{grid-row:1;padding:8px}.counter-code{padding:8px 0;font-size:12px}.counter-note{min-height:65px}}.gLabel rect{fill:#fffcfa;stroke:#b69dc0;stroke-width:1.25}.gLabel text{fill:#2e203e;font:750 18px system-ui,sans-serif;letter-spacing:0}.counter-state{justify-content:flex-start}.gMachine rect{stroke:#6a4b83;stroke-width:2.5}.gDecision polygon{fill:#fff3d9;stroke:#95613c;stroke-width:2.6;transition:fill .45s ease-out,stroke .45s ease-out}.gDecision.hot polygon{fill:#c9ebd9;stroke:#176753}.gDecision.warm polygon{fill:#ffdda8;stroke:#984b16}.graph-key{display:flex;justify-content:center;gap:7px 13px;flex-wrap:wrap;padding:6px 0;color:#503854;font-size:13px}.graph-key span{display:inline-flex;align-items:center;gap:5px;white-space:nowrap}.graph-key i{display:inline-block;flex:0 0 auto;font-style:normal}.key-machine{width:17px;height:10px;border:2px solid #6a4b83;border-radius:999px}.key-check{width:9px;height:9px;border:2px solid #95613c;background:#fff3d9;transform:rotate(45deg);margin:0 3px}.key-edge{font-size:16px;line-height:12px}.key-result{width:13px;height:10px;border:2px solid #816791;border-radius:1px}.counter-data{display:flex;align-items:center;gap:8px;flex-wrap:wrap;margin-top:6px;padding:6px 8px;background:#eee4f6;border-radius:8px}.counter-data>span{font-size:14px;font-weight:750;color:#4f385f}.counter-data code{background:#fffafa;border:1px solid #dbcae5;border-radius:4px;padding:1px 7px;font-size:14px;white-space:nowrap;font-variant-numeric:tabular-nums}.counter-data strong{display:inline-block;min-width:1ch;text-align:center}#liveCount.changed{animation:count-write .65s ease-out;background:#caf0db;border-radius:3px}@keyframes count-write{from{background:#6cbf96}to{background:#caf0db}}.counter-note{display:grid;min-height:0;align-items:start}.counter-note>*{grid-area:1/1}.counter-note-sizing{visibility:hidden;pointer-events:none}@media(prefers-reduced-motion:reduce){#liveCount.changed,.gDecision polygon{animation:none;transition:none}}.gDemoEdge{fill:none;stroke:#816791;stroke-width:2;stroke-dasharray:4 4}.gDemo text{font:750 16px system-ui,sans-serif;fill:#503854}.gDemo text.gDemoSub{font:600 13px system-ui,sans-serif}.gDecision circle{fill:#806792}.gDecision text{font:700 17px ui-monospace,monospace;fill:#443150}.gDecision.hot circle{fill:#176753}.gDecision.hot text{fill:#125742}.gDecision.warm circle{fill:#984b16}.gDecision.warm text{fill:#823b13}.gLabel text{paint-order:stroke fill;stroke:#f8eaf0;stroke-width:5px;stroke-linejoin:round}#stateLayer>g[visibility=hidden]{display:none}.flowGuide{fill:none;stroke:none;pointer-events:none}.flowShape{fill:#80638d;stroke:none;transition:fill .4s ease-out}.flowGuide.hot+.flowShape{fill:#176753}.flowGuide.warm+.flowShape{fill:#984b16}#edgeDemo+.flowShape{fill:#a07d9f}.graphDataName{font:650 13px system-ui,sans-serif;fill:#503854}.graphData text:not(.graphDataName){font:700 16px system-ui,sans-serif}.graphData tspan{font-weight:850}.countTint{fill:#c8efe5}.limitTint{fill:#ebdcff}.countInk{fill:#0f6055}.limitInk{fill:#582794}.tokenData text{font:850 14px ui-monospace,monospace}.counter-code mark{background:none;font-weight:800}.countCode{color:#8de5d0}.limitCode{color:#d8b8ff}.graphData #liveCount.changed{fill:#073e36;stroke:#7fe5bc;stroke-width:3;paint-order:stroke fill;animation:none}@media(prefers-reduced-motion:reduce){.flowShape{transition:none}}.flowGuide.hot+.flowShape,.flowGuide.warm+.flowShape{fill:#334a62}.gNode.true-result rect,.gNode.false-result rect{fill:#edf0f6}.gNode.hot rect,.gNode.warm rect{fill:#dce5ee;stroke:#4d647d}.gDecision.hot circle,.gDecision.warm circle{fill:#334a62}.gDecision.hot text,.gDecision.warm text{fill:#334a62}.badgeLead{stroke:#62758a;stroke-width:1.25}.counter-code i{font-style:normal}.omega-keyword{color:#ffc694}.omega-contract{color:#f1b3df}.omega-type{color:#a9d6ff}.omega-function{color:#fbdeae}.omega-literal{color:#ffd59e}.omega-punctuation{color:#d4c0e2}.badgeLead{fill:none;stroke:#647b90;stroke-width:1.5;stroke-linecap:round}.gDemo text.gDemoData{font:700 15px ui-monospace,monospace}.gDemoData .countInk{fill:#0f6055}.gDemoData .limitInk{fill:#582794}.recordBox{fill:#fffaf8;stroke:#9b80ab;stroke-width:1.4}.recordDivider{fill:none;stroke:#d3c1dc;stroke-width:1.2}.recordCard text.recordLabel{font:700 13px system-ui,sans-serif;fill:#51405d}.recordCard text.recordName{font:800 16px ui-monospace,monospace;fill:#2e203e}.recordCard text.recordField{font:700 13px system-ui,sans-serif}.recordCard text.recordValue{font:850 17px ui-monospace,monospace}.recordCard text.countInk{fill:#0f6055}.recordCard text.limitInk{fill:#582794}.traceTag{display:inline-block;font-size:13px;color:#594367;margin-top:2px;font-weight:650}#gFalse rect{stroke-dasharray:4 3}#gFalse text{fill:#564963}.gDecision text.guardRole{font:700 12px system-ui,sans-serif;fill:#60496a;letter-spacing:.045em}.gDecision .countInk{fill:#0f6055}.gDecision .limitInk{fill:#582794}#liveCount.changed,#gBadgeCount.changed{transform-box:fill-box;transform-origin:center;animation:record-number-pulse .7s cubic-bezier(.18,.9,.29,1) both}@keyframes record-number-pulse{0%{transform:scale(1)}32%{transform:scale(1.34)}100%{transform:scale(1)}}@media(prefers-reduced-motion:reduce){#liveCount.changed,#gBadgeCount.changed{animation:none}}.gDecision text{paint-order:stroke fill;stroke:#f1e4f5;stroke-width:2.8px;stroke-linejoin:round}.counter-grid{position:relative}.exampleFade{position:absolute;inset:0;display:grid;place-items:center;z-index:2;pointer-events:none;opacity:0;visibility:hidden;background:linear-gradient(115deg,rgba(255,240,228,.975),rgba(241,228,255,.975));transition:opacity .5s ease-in-out,visibility 0s linear .5s}.exampleFade.visible{opacity:1;visibility:visible;transition-delay:0s}.exampleFadeText{text-align:center;padding:18px;max-width:420px}.exampleFadeText p{margin:9px 0;color:#523d64}.exampleFadeText h2{font-size:clamp(1.6rem,4vw,2.5rem)}@media(prefers-reduced-motion:reduce){.exampleFade{transition:none}}.counterControls{display:flex;align-items:center;gap:8px;flex-wrap:wrap}.counterControls label{white-space:nowrap}.counterControls output{min-width:5ch;display:inline-block;font-variant-numeric:tabular-nums}.counterControls input{width:clamp(72px,16vw,150px);accent-color:#5b4477;cursor:pointer}.counterControls input:focus-visible{outline:3px solid #7048a1;outline-offset:3px}#exampleFade{transition:none}#liveCount.changed,#gBadgeCount.changed{animation:none;transform:scale(var(--number-scale,1))}/* Code pane only; preserve the diagram palette and playback. */\n.counter-code{padding:clamp(13px,2.3vw,24px) 0;margin:0;background:#2c2238;color:#f5eef7;font-family:\"Cascadia Code\",\"SFMono-Regular\",Consolas,\"Liberation Mono\",monospace;font-size:clamp(11px,1.2vw,13.5px);line-height:1.58;font-weight:450;font-variant-ligatures:none;tab-size:4;overflow:auto;scrollbar-color:#826d92 #2c2238}\n.counter-code>code{display:block;min-width:max-content;font:inherit;color:inherit}\n.counter-code [data-code-line]{position:relative;border:0;padding:0 1.1em 0 3.85em;min-height:1.58em;line-height:inherit;font-weight:inherit;background:none}\n.counter-code [data-code-line]::before{content:attr(data-code-line);position:absolute;inset:0 auto 0 0;width:2.75em;box-sizing:border-box;padding-right:.65em;color:#afa0bc;text-align:right;border-right:1px solid #473951;font-variant-numeric:tabular-nums;user-select:none;pointer-events:none}\n.counter-code [data-code-line].current{background:#443652;color:#f5eef7;box-shadow:inset 3px 0 #f6c7a3}\n.counter-code [data-code-line].current::before{color:#f6c7a3;border-right-color:#665474}\n.counter-code .omega-keyword{color:#e1baff}.counter-code .omega-contract{color:#ffc4a6}.counter-code .omega-type{color:#c2d3f8}.counter-code .omega-function{color:#fae1bd}.counter-code .omega-literal{color:#f8d4b2}.counter-code .omega-punctuation{color:#c0b0cb}\n.counter-code .countCode{color:#a7ecdf}.counter-code .limitCode{color:#ddc7ff}\n@media(max-width:720px){.counter-code{padding:12px 0;font-size:clamp(11px,3.15vw,13px)}.counter-code [data-code-line]{padding-left:3.25em}.counter-code [data-code-line]::before{width:2.4em}}\n.counter-state{position:relative}.counter-state #counterVisual{width:100%;min-width:0}.counter-state .exampleFade{background:transparent;z-index:1;padding:16px}.counter-note{width:100%;min-height:5.15rem;padding:13px 12px 7px;text-align:center;align-items:start}.counter-note>*{width:100%;max-width:43ch;justify-self:center}.counter-note h2{font-size:clamp(1rem,2vw,1.22rem);line-height:1.25;font-weight:780;text-wrap:balance}.counter-note p{margin:.35em auto 0;max-width:39ch;font-size:.96rem;line-height:1.42;color:#51425e;text-wrap:balance}.counter-note-sizing{visibility:hidden}.exampleFadeText p:last-child{max-width:36ch;margin:10px auto 0;text-wrap:balance}@media(max-width:420px){.counter-note{padding:10px 6px 5px}}.counter-note-current{border-radius:10px;background-color:rgb(205 174 239 / var(--caption-cue,0))}#counterVisual{--track-plum:#80638d}#counterVisual .flowGuide+.flowShape{fill:var(--track-plum);transition:none}#gSwitchRail{stroke:var(--track-plum)}#counterVisual .countTint{fill:#a9e8d2}#counterVisual .limitTint{fill:#e9d4ff}#counterLesson .countCode{color:#8cf0c1}#counterLesson .limitCode{color:#e3b7ff}#counterVisual[data-inactive-branch=\"true\"] :is(#edgeTrue+.flowShape,#edgeAdvance+.flowShape),#counterVisual[data-inactive-branch=\"false\"] #edgeFalse+.flowShape{opacity:var(--inactive-track,1)}\n#counterVisual[data-inactive-branch=\"true\"] :is(#gAdvance,#gTrue),#counterVisual[data-inactive-branch=\"false\"] #gFalse{opacity:var(--inactive-content,1)}\n#counterVisual .gNode .gMachineTitle{font-size:18px}#counterVisual .gNode .gBorrow{font:650 12px ui-monospace,monospace;letter-spacing:-.2px;fill:#51405d}.graph-key .key-state{box-sizing:border-box;width:13px;height:13px;border:3px solid #31465c;border-radius:50%;background:#e8f0fa;box-shadow:0 0 0 1px #fff9f3}\n:host{display:block;margin:1.4rem 0;font:15px system-ui,sans-serif;color:#30243d;isolation:isolate}.counter-head h3{margin:0;font-size:24px;letter-spacing:-.025em}@media(max-width:740px){.counter-grid{grid-template-columns:minmax(0,1fr)}}</style><section class=\"counter\" id=\"counterLesson\" aria-labelledby=\"counterTitle\"><div class=\"counter-head\"><div><h3 id=\"counterTitle\">Counter</h3><span class=\"traceTag\" id=\"exampleNumber\">Example 1 of 2 · one call</span></div><div class=\"counterControls\"><label for=\"counterSpeed\">Speed <output id=\"counterSpeedValue\" for=\"counterSpeed\">1×</output></label><input id=\"counterSpeed\" type=\"range\" min=\"0\" max=\"10\" step=\"1\" value=\"3\" aria-label=\"Animation speed\" aria-valuetext=\"1 times\"><button id=\"counterPlayback\" type=\"button\">Pause</button></div></div><div class=\"counter-grid\"><pre class=\"counter-code\" aria-label=\"Counter example from the Omega language guide\"><code><span data-code-line=\"1\"><i class=\"omega-type\">data</i> <i class=\"omega-type\">Counter</i></span><span data-code-line=\"2\"><i class=\"omega-contract\">requires</i> <mark class=\"countCode\">count</mark> <i class=\"omega-keyword\">&lt;=</i> <mark class=\"limitCode\">limit</mark></span><span data-code-line=\"3\"><i class=\"omega-punctuation\">{</i></span><span data-code-line=\"4\">    <mark class=\"countCode\">count</mark><i class=\"omega-punctuation\">:</i> <i class=\"omega-type\">u32</i><i class=\"omega-punctuation\">;</i></span><span data-code-line=\"5\">    <mark class=\"limitCode\">limit</mark><i class=\"omega-punctuation\">:</i> <i class=\"omega-type\">u32</i><i class=\"omega-punctuation\">;</i></span><span data-code-line=\"6\"><i class=\"omega-punctuation\">}</i></span><span data-code-line=\"7\"> </span><span data-code-line=\"8\"><i class=\"omega-type\">machine</i> <i class=\"omega-function\">bump</i><i class=\"omega-punctuation\">(</i>counter<i class=\"omega-punctuation\">:</i> <i class=\"omega-keyword\">@</i><i class=\"omega-keyword\">mutable</i> <i class=\"omega-type\">Counter</i><i class=\"omega-punctuation\">)</i> <i class=\"omega-keyword\">-&gt;</i> <i class=\"omega-type\">bool</i> <i class=\"omega-punctuation\">{</i></span><span data-code-line=\"9\">    <i class=\"omega-keyword\">transition</i> counter<i class=\"omega-punctuation\">.</i><mark class=\"countCode\">count</mark> <i class=\"omega-keyword\">&lt;</i> counter<i class=\"omega-punctuation\">.</i><mark class=\"limitCode\">limit</mark> <i class=\"omega-punctuation\">{</i></span><span data-code-line=\"10\">        <i class=\"omega-literal\">true</i> <i class=\"omega-keyword\">-&gt;</i> <i class=\"omega-function\">advance</i><i class=\"omega-punctuation\">(</i>counter<i class=\"omega-punctuation\">)</i><i class=\"omega-punctuation\">,</i></span><span data-code-line=\"11\">        <i class=\"omega-literal\">false</i> <i class=\"omega-keyword\">-&gt;</i> <i class=\"omega-literal\">false</i><i class=\"omega-punctuation\">,</i></span><span data-code-line=\"12\">    <i class=\"omega-punctuation\">}</i></span><span data-code-line=\"13\"> </span><span data-code-line=\"14\">    <i class=\"omega-type\">machine</i> <i class=\"omega-function\">advance</i><i class=\"omega-punctuation\">(</i>counter<i class=\"omega-punctuation\">:</i> <i class=\"omega-keyword\">@</i><i class=\"omega-keyword\">mutable</i> <i class=\"omega-type\">Counter</i><i class=\"omega-punctuation\">)</i> <i class=\"omega-keyword\">-&gt;</i> <i class=\"omega-type\">bool</i></span><span data-code-line=\"15\">    <i class=\"omega-contract\">requires</i> counter<i class=\"omega-punctuation\">.</i><mark class=\"countCode\">count</mark> <i class=\"omega-keyword\">&lt;</i> counter<i class=\"omega-punctuation\">.</i><mark class=\"limitCode\">limit</mark></span><span data-code-line=\"16\">    <i class=\"omega-punctuation\">{</i></span><span data-code-line=\"17\">        counter<i class=\"omega-punctuation\">.</i><mark class=\"countCode\">count</mark> <i class=\"omega-keyword\">=</i> counter<i class=\"omega-punctuation\">.</i><mark class=\"countCode\">count</mark> <i class=\"omega-keyword\">+</i> <i class=\"omega-literal\">1</i><i class=\"omega-punctuation\">;</i></span><span data-code-line=\"18\">        <i class=\"omega-literal\">true</i></span><span data-code-line=\"19\">    <i class=\"omega-punctuation\">}</i></span><span data-code-line=\"20\"><i class=\"omega-punctuation\">}</i></span></code></pre><div class=\"counter-state\"><div id=\"counterVisual\"><figure class=\"stategraph\" aria-labelledby=\"graph-title\">\n <svg viewBox=\"0 0 640 383\" role=\"img\" aria-labelledby=\"graph-title graph-description\">\n <title id=\"graph-title\">Counter state machine: one guard, two possible branches</title>\n <desc id=\"graph-description\">The switch at the fork turns to connect the chosen path before the execution token passes. The path not taken dims along with its label and destination. Two independent examples each call bump once. An interlude separates the completed first call from a new example with a fresh Counter. The guide itself does not call bump. Within each call the Counter stays owned by the caller. The Counter card and the moving badge mirror the same live record, updated in place through mutable access.</desc>\n <defs><linearGradient id=\"graphPaper\" x2=\"1\" y2=\"1\" gradientUnits=\"objectBoundingBox\"><stop stop-color=\"#ffe0c7\"/><stop offset=\"1\" stop-color=\"#e9ddfc\"/></linearGradient><radialGradient id=\"stateGlowMint\"><stop offset=\"15%\" stop-color=\"#b7c9e0\" stop-opacity=\".9\"/><stop offset=\"58%\" stop-color=\"#b7c9e0\" stop-opacity=\".48\"/><stop offset=\"100%\" stop-color=\"#b7c9e0\" stop-opacity=\"0\"/></radialGradient><radialGradient id=\"stateGlowAmber\"><stop offset=\"15%\" stop-color=\"#b7c9e0\" stop-opacity=\".9\"/><stop offset=\"58%\" stop-color=\"#b7c9e0\" stop-opacity=\".48\"/><stop offset=\"100%\" stop-color=\"#b7c9e0\" stop-opacity=\"0\"/></radialGradient></defs>\n <rect x=\"0\" y=\"0\" width=\"640\" height=\"383\" rx=\"20\" fill=\"url(#graphPaper)\"/>\n \n <circle cx=\"320\" cy=\"148\" r=\"22\" fill=\"#f7ebf7\" stroke=\"#b49abd\" stroke-width=\"1.35\" aria-hidden=\"true\"/>\n <path id=\"edgeEntry\" d=\"M320 66 L320 148\" class=\"flowGuide\"/><path class=\"flowShape\" d=\"M317.8 66 H322.2 V148 H317.8 Z\"/>\n <path id=\"edgeTrue\" d=\"M320 148 Q309.042 158.685 302.638 161.511 C264.342 178.412 181.408 178.340 155.000 213.000\" class=\"flowGuide\"/><path class=\"flowShape\" d=\"M301.749 159.498 L299.160 160.587 L296.434 161.634 L293.579 162.640 L290.602 163.609 L287.511 164.542 L284.313 165.445 L281.016 166.318 L277.627 167.167 L274.153 167.993 L270.602 168.801 L266.982 169.593 L263.298 170.374 L259.558 171.146 L255.770 171.913 L251.941 172.679 L248.077 173.447 L244.185 174.220 L240.273 175.003 L236.348 175.798 L232.416 176.610 L228.484 177.442 L224.560 178.298 L220.649 179.180 L216.760 180.094 L212.899 181.042 L209.073 182.028 L205.288 183.057 L201.551 184.130 L197.870 185.254 L194.250 186.431 L190.699 187.665 L187.224 188.960 L183.830 190.320 L180.526 191.750 L177.317 193.253 L174.210 194.834 L171.213 196.497 L168.332 198.246 L165.575 200.087 L162.948 202.024 L160.311 198.628 L155.000 213.000 L168.283 208.896 L165.646 205.500 L168.100 203.690 L170.694 201.959 L173.421 200.303 L176.274 198.720 L179.246 197.207 L182.331 195.762 L185.521 194.382 L188.809 193.064 L192.188 191.805 L195.651 190.602 L199.191 189.451 L202.800 188.350 L206.471 187.294 L210.197 186.282 L213.972 185.309 L217.787 184.373 L221.636 183.468 L225.512 182.594 L229.407 181.744 L233.315 180.918 L237.229 180.109 L241.141 179.317 L245.045 178.535 L248.934 177.762 L252.800 176.994 L256.638 176.227 L260.439 175.457 L264.198 174.681 L267.907 173.895 L271.560 173.095 L275.149 172.279 L278.669 171.442 L282.112 170.580 L285.472 169.689 L288.743 168.766 L291.917 167.807 L294.989 166.808 L297.952 165.764 L300.800 164.671 L303.526 163.524 Z\"/>\n <path id=\"edgeFalse\" d=\"M320 148 Q333.845 153.778 340.220 156.668 C392.672 180.450 459.433 222.128 485.000 305.000\" class=\"flowGuide\"/><path class=\"flowShape\" d=\"M339.312 158.672 L343.051 160.387 L346.833 162.164 L350.653 164.004 L354.507 165.909 L358.391 167.882 L362.300 169.923 L366.229 172.036 L370.175 174.221 L374.133 176.480 L378.098 178.816 L382.066 181.229 L386.033 183.723 L389.994 186.298 L393.945 188.957 L397.881 191.702 L401.798 194.533 L405.691 197.454 L409.557 200.465 L413.390 203.569 L417.187 206.767 L420.942 210.061 L424.653 213.454 L428.313 216.947 L431.920 220.541 L435.467 224.239 L438.952 228.042 L442.370 231.952 L445.716 235.972 L448.987 240.103 L452.177 244.346 L455.283 248.704 L458.299 253.179 L461.223 257.773 L464.049 262.487 L466.773 267.324 L469.391 272.285 L471.899 277.373 L474.292 282.589 L476.565 287.935 L478.715 293.414 L474.691 294.928 L485.000 305.000 L486.858 290.350 L482.833 291.864 L480.638 286.270 L478.316 280.810 L475.872 275.482 L473.311 270.285 L470.636 265.217 L467.853 260.276 L464.966 255.460 L461.980 250.768 L458.898 246.197 L455.727 241.747 L452.470 237.414 L449.132 233.198 L445.717 229.096 L442.231 225.107 L438.677 221.229 L435.060 217.459 L431.385 213.796 L427.656 210.238 L423.878 206.783 L420.055 203.430 L416.192 200.176 L412.293 197.019 L408.363 193.958 L404.406 190.990 L400.427 188.114 L396.431 185.327 L392.421 182.629 L388.403 180.016 L384.380 177.487 L380.358 175.040 L376.340 172.674 L372.331 170.385 L368.336 168.173 L364.359 166.035 L360.405 163.970 L356.478 161.975 L352.582 160.049 L348.722 158.190 L344.903 156.396 L341.129 154.665 Z\"/>\n <g aria-hidden=\"true\" fill=\"none\" stroke-width=\"4.4\" stroke-linecap=\"butt\">\n  <path id=\"gSwitchRail\" d=\"M320 147.6 Q320 153 320 159\" stroke=\"#334a62\" stroke-linecap=\"round\"/>\n  <circle cx=\"320\" cy=\"148\" r=\"6.25\" fill=\"#fff9f3\" stroke=\"#514d58\" stroke-width=\"1.05\"/>\n  <circle id=\"gSwitchPin\" cx=\"320\" cy=\"148\" r=\"3.6\" fill=\"#77727a\"/>\n </g>\n <path id=\"edgeAdvance\" d=\"M155 269 L155 305\" class=\"flowGuide\"/><path class=\"flowShape\" d=\"M152.80 269.00 L152.80 269.72 L152.80 270.44 L152.80 271.16 L152.80 271.88 L152.80 272.59 L152.80 273.31 L152.80 274.03 L152.80 274.75 L152.80 275.47 L152.80 276.19 L152.80 276.91 L152.80 277.62 L152.80 278.34 L152.80 279.06 L152.80 279.78 L152.80 280.50 L152.80 281.22 L152.80 281.94 L152.80 282.66 L152.80 283.38 L152.80 284.09 L152.80 284.81 L152.80 285.53 L152.80 286.25 L152.80 286.97 L152.80 287.69 L152.80 288.41 L152.80 289.12 L152.80 289.84 L152.80 290.56 L152.80 291.28 L152.80 292.00 L148.50 292.00 L155.00 305.00 L161.50 292.00 L157.20 292.00 L157.20 291.28 L157.20 290.56 L157.20 289.84 L157.20 289.12 L157.20 288.41 L157.20 287.69 L157.20 286.97 L157.20 286.25 L157.20 285.53 L157.20 284.81 L157.20 284.09 L157.20 283.38 L157.20 282.66 L157.20 281.94 L157.20 281.22 L157.20 280.50 L157.20 279.78 L157.20 279.06 L157.20 278.34 L157.20 277.62 L157.20 276.91 L157.20 276.19 L157.20 275.47 L157.20 274.75 L157.20 274.03 L157.20 273.31 L157.20 272.59 L157.20 271.88 L157.20 271.16 L157.20 270.44 L157.20 269.72 L157.20 269.00 Z\"/>\n \n \n \n \n \n \n \n \n \n \n \n \n \n<g id=\"gGuard\" class=\"gDecision\"><text x=\"320\" y=\"184\" text-anchor=\"middle\" class=\"guardRole\">transition</text><text x=\"320\" y=\"204\" text-anchor=\"middle\"><tspan class=\"countInk\">count</tspan> &lt; <tspan class=\"limitInk\">limit</tspan></text></g><g class=\"gLabel\"><text id=\"gTrueLabel\" visibility=\"hidden\" x=\"155\" y=\"160\" text-anchor=\"middle\">2 &lt; 3: true</text><text id=\"gFalseLabel\" visibility=\"hidden\" x=\"485\" y=\"160\" text-anchor=\"middle\">3 &lt; 3: false</text></g><g aria-hidden=\"true\" fill=\"none\" stroke=\"none\" pointer-events=\"none\"><path id=\"rail-edgeEntry\" d=\"M266 84 C266 107 266 124 266 143\"/><path id=\"rail-edgeTrue\" d=\"M266 143 C254 157 229 169 211 182\"/><path id=\"rail-edgeAdvance\" d=\"M211 182 C242 183 271 182 286 198 C288 225 286 260 284 284 C257 287 222 289 202 289\"/><path id=\"rail-edgeFalse\" d=\"M266 143 C280 157 333 164 391 183 C454 202 506 230 522 252 C530 265 534 279 537 289\"/></g><g id=\"stateLayer\" aria-hidden=\"true\"><g id=\"gToken\" transform=\"translate(320 75)\"><circle r=\"17\" fill=\"url(#stateGlowMint)\"/><circle r=\"8\" fill=\"#31465c\" stroke=\"white\" stroke-width=\"2.5\"/><circle r=\"3\" fill=\"#e8f0fa\"/><g id=\"gBadge\"><path class=\"badgeLead\" visibility=\"hidden\"/><g id=\"gBadgeCells\" class=\"tokenData\" transform=\"translate(-74.5 7)\"><rect width=\"41\" height=\"22\" rx=\"7\" fill=\"#fffaf7\" stroke=\"#cdbad9\"/><rect x=\"2.5\" y=\"2.5\" width=\"16\" height=\"17\" rx=\"4\" class=\"countTint\"/><rect x=\"22.5\" y=\"2.5\" width=\"16\" height=\"17\" rx=\"4\" class=\"limitTint\"/><text id=\"gBadgeCount\" x=\"10\" y=\"15.5\" text-anchor=\"middle\" class=\"countInk\">2</text><text x=\"31\" y=\"15.5\" text-anchor=\"middle\" class=\"limitInk\">3</text></g></g></g></g><g id=\"gDemo\" class=\"gDemo recordCard\" transform=\"translate(0 -10)\" aria-label=\"Counter data, updated through the mutable borrow\">\n <rect x=\"13\" y=\"25\" width=\"163\" height=\"57\" rx=\"8\" class=\"recordBox\"/>\n <path d=\"M14 46 H175\" class=\"recordDivider\"/>\n <text x=\"22\" y=\"40\" class=\"recordName\">Counter</text>\n <rect x=\"18\" y=\"51\" width=\"74\" height=\"25\" rx=\"4\" class=\"countTint\"/>\n <rect x=\"97\" y=\"51\" width=\"74\" height=\"25\" rx=\"4\" class=\"limitTint\"/>\n <text x=\"24\" y=\"68\" class=\"recordField countInk\">count</text>\n <text x=\"83\" y=\"69\" text-anchor=\"end\" id=\"liveCount\" class=\"recordValue countInk\">2</text>\n <text x=\"103\" y=\"68\" class=\"recordField limitInk\">limit</text>\n <text x=\"162\" y=\"69\" text-anchor=\"end\" class=\"recordValue limitInk\">3</text>\n </g><g id=\"gEntry\" class=\"gNode gMachine\"><rect x=\"226\" y=\"21\" width=\"188\" height=\"45\" rx=\"22.5\"/><text x=\"320\" y=\"41\" text-anchor=\"middle\" class=\"gMachineTitle\">bump</text><text id=\"gBumpBorrow\" x=\"320\" y=\"56\" text-anchor=\"middle\" class=\"gBorrow\">counter: @mutable Counter</text></g><g id=\"gAdvance\" class=\"gNode gMachine\"><rect x=\"50\" y=\"213\" width=\"210\" height=\"56\" rx=\"28\"/><text x=\"155\" y=\"238\" text-anchor=\"middle\" class=\"gMachineTitle\">advance: count + 1</text><text id=\"gAdvanceBorrow\" x=\"155\" y=\"255\" text-anchor=\"middle\" class=\"gBorrow\">counter: @mutable Counter</text></g><g id=\"gTrue\" class=\"gNode true-result\"><rect x=\"50\" y=\"305\" width=\"210\" height=\"58\" rx=\"4\"/><text x=\"155\" y=\"330\" text-anchor=\"middle\">count becomes 3</text><text x=\"155\" y=\"350\" text-anchor=\"middle\" class=\"gSub\">return true</text></g><g id=\"gFalse\" class=\"gNode false-result\"><rect x=\"380\" y=\"305\" width=\"210\" height=\"58\" rx=\"4\"/><text x=\"485\" y=\"330\" text-anchor=\"middle\">count stays 3</text><text x=\"485\" y=\"350\" text-anchor=\"middle\" class=\"gSub\">return false · no write</text></g></svg>\n </figure><div class=\"graph-key\" aria-label=\"Graph symbols\"><span><i class=\"key-machine\"></i> Machine</span><span><i class=\"key-edge\">→</i> Transition</span><span><i class=\"key-result\"></i> Result</span><span title=\"Current execution position and its live values\"><i class=\"key-state\" aria-hidden=\"true\"></i> State</span></div>\n\n<div class=\"counter-note\" id=\"counterNote\"><div class=\"counter-note-current\" id=\"currentCaption\"><h2 id=\"counterBeat\">Call bump with room left</h2><p id=\"counterWhy\">The starting Counter has count 2 and limit 3.</p></div></div></div><div class=\"exampleFade\" id=\"exampleFade\" aria-hidden=\"true\"><div class=\"exampleFadeText\"><p>Separate examples</p><h2 id=\"fadeHeading\"></h2><p id=\"fadeWhy\"></p></div></div></div></div></section>";
const learnTheme = document.createElement('style');
learnTheme.dataset.learnChapterTheme = 'paper-clay-sage';
learnTheme.textContent = "\n:host{color:var(--ink,#2e2a24);font-family:\"Source Serif 4\",Georgia,serif}\n.counter{background:var(--paper,#f4efe4);border:1px solid var(--rule,rgba(46,42,36,.14));border-radius:12px;box-shadow:0 1px 0 rgba(255,255,255,.5) inset}\n.counter .counter-head{background:var(--paper-deep,#ece4d3);border-bottom:1px solid var(--rule);padding:.75rem 1rem}\n.counter .counter-head h3{font-family:\"Source Serif 4\",Georgia,serif;font-weight:600;font-size:1.35rem;letter-spacing:0;color:var(--ink)}\n.counter .traceTag,.counter .counterControls,.counter .graph-key{font-family:\"Hanken Grotesk\",system-ui,sans-serif;color:var(--ink-soft);font-size:.81rem}\n.counter .counterControls input{accent-color:var(--clay)}\n.counter .counterControls button{font:600 .82rem \"Hanken Grotesk\",system-ui,sans-serif;background:var(--paper);color:var(--clay-deep);border:1px solid var(--clay);border-radius:5px;box-shadow:none;padding:.3rem .62rem}\n.counter .counterControls button:focus-visible,.counter .counterControls input:focus-visible{outline:2px solid var(--clay);outline-offset:2px}\n.counter .counter-code{background:var(--card,#efe9d7);color:var(--ink);border-color:var(--rule);font-family:ui-monospace,\"Cascadia Mono\",Consolas,monospace}\n.counter .counter-code [data-code-line]{color:var(--ink)}\n.counter .counter-code [data-code-line]::before{color:var(--ink-soft)}\n.counter .counter-code [data-code-line].current{background:var(--sage-wash,rgba(143,163,130,.28));border-color:var(--clay);color:var(--ink);font-weight:inherit}\n.counter .counter-code [data-code-line].current::before{color:var(--clay-deep)}\n.counter .counter-code .omega-keyword,.counter .counter-code .omega-contract{color:var(--clay-deep);font-weight:600}\n.counter .counter-code .omega-type,.counter .counter-code .omega-function{color:#221e19;font-weight:600}\n.counter .counter-code .omega-literal{color:#7c4724}\n.counter .counter-code .omega-punctuation{color:var(--ink-soft)}\n#counterLesson .counter-code .countCode{color:#0b6452}\n#counterLesson .counter-code .limitCode{color:#633280}\n.counter .counter-state{background:var(--paper,#f4efe4)}\n#counterVisual{--track-plum:var(--clay,#b0403a)}\n#graphPaper stop:first-child{stop-color:#f8f3e8}\n#graphPaper stop:last-child{stop-color:#efe6d3}\n.stategraph svg>circle[aria-hidden=\"true\"]{fill:#f6ecda;stroke:#b09578}\n.counter .gNode rect,.counter .recordBox{fill:#f9f3e6;stroke:#a8967c}\n.counter .gNode.hot rect,.counter .gNode.warm rect{fill:#e3e7d1;stroke:#738367}\n.counter .gNode text,.counter #counterVisual .gNode .gBorrow{fill:var(--ink)}\n.counter .gDemo text.recordName,.counter .gDemo text.recordLabel,.counter .gDecision text.guardRole{fill:var(--ink-soft)}\n.counter .gDecision text,.counter .gLabel text{stroke:#f4ead7;fill:var(--ink)}\n.counter .gDecision .countInk{fill:#0f6055}\n.counter .gDecision .limitInk{fill:#582794}\n.counter .key-machine,.counter .key-result{border-color:#8b765e}\n.counter .key-edge{color:var(--clay)}\n.counter .counter-note h2,.counter .exampleFadeText h2{font-family:\"Source Serif 4\",Georgia,serif;color:var(--ink);font-weight:600}\n.counter .counter-note p,.counter .exampleFadeText p{color:var(--ink-soft);font-family:\"Source Serif 4\",Georgia,serif}\n.counter .counter-note-current{background-color:rgb(176 64 58 / calc(var(--caption-cue,0) * .35))}\n";
learnTheme.textContent += "\n#counterVisual .counter-dotted-route{fill:none;stroke:var(--clay,#b0403a);stroke-width:2;stroke-dasharray:2 4.5;stroke-linecap:round;opacity:.46;pointer-events:none}\n#counterVisual[data-inactive-branch=\"true\"] :is([data-route=\"edgeTrue\"],[data-route=\"edgeAdvance\"]),#counterVisual[data-inactive-branch=\"false\"] [data-route=\"edgeFalse\"]{opacity:.24}\n#counterVisual .gNode text:not(.gBorrow),#counterVisual .gLabel text,#counterVisual .gDecision .guardRole{font-family:\"Hanken Grotesk\",system-ui,sans-serif}\n";
learnTheme.textContent += "/* Restore the original Counter code face and responsive metrics. */\n#counterLesson .counter-code{\n font-family:\"Cascadia Code\",\"SFMono-Regular\",Consolas,\"Liberation Mono\",monospace;\n font-size:clamp(11px,1.2vw,13.5px);\n line-height:1.58;\n font-weight:450;\n font-variant-ligatures:none;\n}\n#counterLesson .counter-code>code{font:inherit}\n@media(max-width:720px){#counterLesson .counter-code{font-size:clamp(11px,3.15vw,13px)}}\n";
shadow.append(learnTheme);
const el = id => shadow.getElementById(id);
const root=el('counterLesson');
const reduced=typeof matchMedia==='function'&&matchMedia('(prefers-reduced-motion: reduce)').matches;
const states=[
 {ms:3300,line:8,example:1,count:2,label:'Call bump with room left',why:'The badge follows the caller’s Counter through its mutable borrow.'},
 {ms:4100,line:9,example:1,count:2,label:'2 < 3: take the true branch',why:'The true guard proves advance’s precondition so it can borrow the same Counter.'},
 {ms:3600,line:17,example:1,count:3,label:'Write count = 3',why:'The same Counter’s count changes. Limit stays 3.'},
 {ms:2800,line:18,example:1,count:3,label:'Return true',why:'The first call is finished.'},
 {ms:2850,line:18,example:1,count:3,fade:'Example 1 complete',label:'Example 1 complete',why:'Next: a separate call with a fresh Counter at 3 of 3.'},
 {ms:3400,line:8,example:2,count:3,label:'Call bump with a full Counter',why:'This call starts with a fresh Counter: count 3, limit 3.'},
 {ms:4000,line:9,example:2,count:3,label:'3 < 3 is false',why:'Skip advance, so nothing writes to count.'},
 {ms:2800,line:11,example:2,count:3,label:'Return false',why:'The second call is finished. Count stays 3.'},
 {ms:2850,line:11,example:2,count:3,fade:'Example 2 complete',label:'Example 2 complete',why:'Both calls are done. Replay starts at Example 1.'}
];
let stateIndex=0,frame=null,paused=reduced,elapsed=0,lastWall=null,rate=1,motion=null,comingFromFade=false;
const note=el('counterNote'),caption=el('currentCaption');
let captionPhase=-1,captionKey=null,captionBounces=false;
for(const captionState of states){
 const reserve=document.createElement('div');reserve.className='counter-note-sizing';
 reserve.setAttribute('aria-hidden','true');
 const heading=document.createElement('h2'),body=document.createElement('p');
 heading.textContent=captionState.label;body.textContent=captionState.why;reserve.append(heading,body);note.append(reserve);
}
const lines=[...root.querySelectorAll('[data-code-line]')];
const graphNodes=['gEntry','gGuard','gAdvance','gTrue','gFalse','edgeEntry','edgeTrue','edgeFalse','edgeAdvance'];
let graphPhase=-1;
function place(dot,{x,y}){
 dot.setAttribute('transform','translate('+x+' '+y+')');
}
function placeBadge(dot,position,badgePosition){
 place(dot,position);
 const dx=badgePosition.x-position.x-20.5,dy=badgePosition.y-position.y-11;
 el('gBadgeCells').setAttribute('transform','translate('+dx+' '+dy+')');
 const lead=el('gBadge').querySelector('.badgeLead'),cx=dx+20.5,cy=dy+11;
 const near=Math.max(0,1-20.5/(Math.abs(cx)||1),1-11/(Math.abs(cy)||1));
 const ex=cx*near,ey=cy*near,d=Math.hypot(ex,ey),gap=12.5;
 lead.setAttribute('visibility',d<gap+4?'hidden':'visible');
 if(d>=gap+4)lead.setAttribute('d','M '+(ex*gap/d).toFixed(2)+' '+(ey*gap/d).toFixed(2)+' L '+ex.toFixed(2)+' '+ey.toFixed(2));
}
function rails(edge,gap){
 const path=el(edge),badge=el('rail-'+edge);
 return [path,Math.max(0,path.getTotalLength()-gap),badge,badge.getTotalLength()];
}
function trace(dot,[path,length,badge,badgeLength],progress){
 placeBadge(dot,path.getPointAtLength(length*progress),badge.getPointAtLength(badgeLength*progress));
}
function park(dot,edge,gap){trace(dot,rails(edge,gap),1)}
function follow(dot,edge,gap,delay=0,switching=false){
 motion={dot,rails:rails(edge,gap),delay,switching};
 trace(dot,motion.rails,reduced?1:0);
}
function graph(){
 const dot=el('gToken'),second=states[stateIndex].example===2;
 const highlight=[
  ['gEntry','edgeEntry'],
  ['gGuard','edgeEntry','edgeTrue','gAdvance'],
  ['edgeEntry','edgeTrue','gAdvance','edgeAdvance','gTrue'],
  ['edgeEntry','edgeTrue','edgeAdvance','gTrue'],['gTrue'],
  ['gEntry','edgeEntry'],['gGuard','edgeEntry','edgeFalse','gFalse'],
  ['edgeEntry','edgeFalse','gFalse'],['gFalse']
 ][states[stateIndex].fade?stateIndex-1:stateIndex];
 graphNodes.forEach(x=>{el(x).classList.toggle('hot',highlight.includes(x));el(x).classList.remove('warm')});
 if(graphPhase===stateIndex)return;
 graphPhase=stateIndex;motion=null;
 if(states[stateIndex].fade){park(dot,second?'edgeFalse':'edgeAdvance',13);return}
 if(stateIndex===0||stateIndex===5)follow(dot,'edgeEntry',29,introRevealMs(comingFromFade,reduced));
 else if(stateIndex===1)follow(dot,'edgeTrue',13,725,true);
 else if(stateIndex===2)follow(dot,'edgeAdvance',13);
 else if(stateIndex===3)park(dot,'edgeAdvance',13);
 else if(stateIndex===6)follow(dot,'edgeFalse',13,725,true);
 else park(dot,'edgeFalse',13);
}
function draw(){
 graph();
 const currentState=states[stateIndex],fade=el('exampleFade');
 el('exampleNumber').textContent='Example '+currentState.example+' of 2 · one call';
 fade.setAttribute('aria-hidden',String(!currentState.fade));
 if(currentState.fade){el('fadeHeading').textContent=currentState.fade;el('fadeWhy').textContent=currentState.why}
 const noteStage=currentState.fade?states[stateIndex-1]:currentState;
 if(captionPhase!==stateIndex){
  const key=noteStage.label+'|'+noteStage.why;
  captionBounces=captionKey!==null&&captionKey!==key;
  captionPhase=stateIndex;captionKey=key;
 }
 el('counterBeat').textContent=noteStage.label;el('counterWhy').textContent=noteStage.why;
 for(const id of ['liveCount','gBadgeCount']){
  const count=el(id);count.textContent=currentState.count;count.classList.toggle('changed',stateIndex===2);
 }
 lines.forEach(x=>x.classList.toggle('current',!currentState.fade&&Number(x.dataset.codeLine)===currentState.line));
 const prev=el('counterPlayback');
 prev.textContent=paused?'Resume':'Pause';
 prev.setAttribute('aria-pressed',String(paused));
}
const unit=x=>Math.max(0,Math.min(1,x));
const smooth=x=>x*x*(3-2*x);

/* Dotted routes use the same guide geometry as the animated token.
   A reveal mask fills the existing, one-piece arrow silhouette. */
const svgNs='http://www.w3.org/2000/svg';
const switchRotateMs=255,switchExtendMs=245;
const switchLatchMs=switchRotateMs+switchExtendMs;
function visibleWirePath(d){
 return d.replace(/^M320 148 Q[-.\d]+ [-.\d]+ ([-.\d]+ [-.\d]+) C/,'M$1 C');
}
const wireIds=['edgeEntry','edgeTrue','edgeFalse','edgeAdvance'];
const wireLayers=wireIds.map(id=>{
 const path=el(id),fill=path.nextElementSibling;
 const d=visibleWirePath(path.getAttribute('d'));
 const make=tag=>document.createElementNS(svgNs,tag);
 const dotted=make('path');
 dotted.setAttribute('d',d);
 dotted.setAttribute('class','counter-dotted-route');
 dotted.setAttribute('data-route',id);
 dotted.setAttribute('aria-hidden','true');
 path.before(dotted);
 const mask=make('mask'),stroke=make('path');
 mask.setAttribute('id','counter-reveal-'+id);
 mask.setAttribute('maskUnits','userSpaceOnUse');
 mask.setAttribute('x','0');mask.setAttribute('y','0');mask.setAttribute('width','640');mask.setAttribute('height','383');
 stroke.setAttribute('d',d);stroke.setAttribute('fill','none');stroke.setAttribute('stroke','white');
 stroke.setAttribute('stroke-width','18');stroke.setAttribute('stroke-linecap','butt');
 mask.append(stroke);
 path.ownerSVGElement.querySelector('defs').append(mask);
 const length=stroke.getTotalLength();
 stroke.setAttribute('stroke-dasharray',length+' '+length);
 stroke.setAttribute('stroke-dashoffset',String(length));
 fill.setAttribute('mask','url(#counter-reveal-'+id+')');
 fill.style.visibility='hidden';
 return {fill,stroke,length};
});

/* Same curve and durations as Learn's .wire-draw hover, driven by the
   lesson clock so changing speed or pausing never desynchronizes it. */
function learnWireEase(x){
 if(x<=0||x>=1)return x;
 const cubic=(parameter,firstControl,secondControl)=>3*(1-parameter)*(1-parameter)*parameter*firstControl+3*(1-parameter)*parameter*parameter*secondControl+parameter*parameter*parameter;
 let lowerBound=0,upperBound=1;
 for(let iteration=0;iteration<16;iteration++){
  const parameter=(lowerBound+upperBound)/2;
  if(cubic(parameter,.22,.36)<x)lowerBound=parameter;else upperBound=parameter;
 }
 return cubic((lowerBound+upperBound)/2,1,1);
}
function counterWirePhase(phase){
 if(phase===1)return [2,1,0,0];
 if(phase===2)return [2,2,0,1];
 if(phase===3||phase===4)return [2,2,0,2];
 if(phase===6)return [2,0,1,0];
 return [2,0,2,0];
}
const wireDrawMs=380;
const introRevealMs=(fromFade,skipMotion)=>fromFade&&!skipMotion?500:0;
function learnWireFrame(phase,ms,skipMotion){
 const drawAt=elapsedMs=>[
  skipMotion?1:learnWireEase(Math.max(0,Math.min(1,elapsedMs/wireDrawMs))),
  skipMotion?.92:.92*learnWireEase(Math.max(0,Math.min(1,elapsedMs/220)))
 ];
 if(phase===0||phase===5){
  return [drawAt(ms),[0,0],[0,0],[0,0]];
 }
 const sinceActivation=ms-(phase===1||phase===6?switchLatchMs:0);
 return counterWirePhase(phase).map(v=>v===2?[1,.92]:v===1?drawAt(sinceActivation):[0,0]);
}

function paintCounterWires(){
 const intro=stateIndex===0||stateIndex===5;
 const time=elapsed-(intro?introRevealMs(comingFromFade,reduced):0);
 if(intro)el('gEntry').classList.toggle('hot',reduced||time>=0);
 const values=learnWireFrame(stateIndex,time,reduced);
 for(let layerIndex=0;layerIndex<wireLayers.length;layerIndex++){
  const {fill,stroke,length}=wireLayers[layerIndex],[progress,opacity]=values[layerIndex];
  fill.style.visibility=progress>0?'visible':'hidden';
  fill.style.opacity=String(opacity);
  if(progress>=1)fill.removeAttribute('mask');
  else{
   fill.setAttribute('mask','url(#counter-reveal-'+wireIds[layerIndex]+')');
   stroke.setAttribute('stroke-dashoffset',String(length*(1-progress)));
  }
 }
}
function switchPinPulse(phase,ms,skipMotion){
 const timeSinceLatch=ms-switchLatchMs;
 if(skipMotion||(phase!==1&&phase!==6)||timeSinceLatch<=0||timeSinceLatch>=235)return 1;
 const bump=timeSinceLatch<70?smooth(timeSinceLatch/70):1-smooth((timeSinceLatch-70)/165);
 return 1+.2*bump;
}
function paint(){
 const cue=!reduced&&captionBounces&&!comingFromFade?.36*(1-smooth(unit(elapsed/410))):0;
 caption.style.setProperty('--caption-cue',String(cue));
 const currentState=states[stateIndex],fade=el('exampleFade');
 const alpha=currentState.fade?(reduced?1:smooth(unit(elapsed/500))):comingFromFade&&!reduced?1-smooth(unit(elapsed/500)):0;
 fade.classList.toggle('visible',alpha>0);fade.style.opacity=String(alpha);
 const visual=el('counterVisual');visual.style.opacity=String(1-alpha);visual.setAttribute('aria-hidden',String(alpha>=1));
 // Polar interpolation makes the arm rotate about its pivot;
 // the endpoint tangent relaxes into the fixed rail at the rim.
 const ports=[[-0.90951183, -0.24567079], [1.16580388, -0.02069066]];
 const engaged=stateIndex!==0&&stateIndex!==5;
 const instant=reduced||stateIndex!==1&&stateIndex!==6;
 // The condition has already been evaluated when the switch starts turning.
 // Reveal only its actual outcome; don't wait for the physical connection.
 const labelAlpha=instant?1:.36+.64*smooth(unit(elapsed/215));
 for(const [id,example] of [['gTrueLabel',1],['gFalseLabel',2]]){
  const shown=engaged&&currentState.example===example,label=el(id);
  label.setAttribute('visibility',shown?'visible':'hidden');
  label.setAttribute('opacity',shown?String(labelAlpha):'0');
 }
 const rotation=!engaged?0:instant?1:smooth(unit(elapsed/switchRotateMs));
 const extension=!engaged?0:instant?1:smooth(unit((elapsed-switchRotateMs)/switchExtendMs));
 const [turn,tangentOffset]=ports[currentState.example-1];
 const angle=turn*rotation,radius=11+11*extension;
 const x=320+radius*Math.sin(angle),y=148+radius*Math.cos(angle);
 const tangent=angle+tangentOffset*extension;
 const overlap=.4*extension;
 const fmt=n=>n.toFixed(3);
 const switchRail=el('gSwitchRail');
 switchRail.setAttribute('d','M320 147.6 Q'+[x-7*Math.sin(tangent),y-7*Math.cos(tangent),x+overlap*Math.sin(tangent),y+overlap*Math.cos(tangent)].map(fmt).join(' '));
 const latched=extension>=1;
 const dim=!latched?0:instant?1:smooth(unit((elapsed-500)/185));
 visual.setAttribute('data-inactive-branch',latched?(currentState.example===1?'false':'true'):'none');
 visual.style.setProperty('--inactive-track',String(1-.65*dim));
 visual.style.setProperty('--inactive-content',String(1-.54*dim));
 const pin=el('gSwitchPin'),pulse=switchPinPulse(stateIndex,elapsed,reduced);
 pin.style.setProperty('fill',latched?'var(--clay,#b0403a)':'#77727a');
 pin.setAttribute('r',String(3.6*pulse));
 pin.previousElementSibling.setAttribute('r',String(6.25*pulse));
 const approach=!motion?.switching||reduced?1:smooth(unit((elapsed-510)/(motion.delay-510)));
 const travel=!motion||reduced?1:1-Math.pow(1-unit((elapsed-motion.delay)/1450),3);
 paintCounterWires();
 if(motion&&!reduced){
  if(motion.switching&&elapsed<motion.delay){
   placeBadge(motion.dot,{x:320,y:119+29*approach},{x:266,y:143});
  }else trace(motion.dot,motion.rails,travel);
 }
 if(stateIndex===2){
  const scale=reduced?1:1+.29*Math.sin(Math.PI*unit(elapsed/700));
  for(const id of ['liveCount','gBadgeCount'])el(id).style.setProperty('--number-scale',String(scale));
 }
}
function tick(now){
 frame=null;
 if(paused||root.hidden||document.hidden){lastWall=null;return}
 if(lastWall!==null)elapsed+=Math.min(100,Math.max(0,now-lastWall))*rate;
 lastWall=now;
 if(elapsed>=states[stateIndex].ms){
  const previous=states[stateIndex];elapsed-=previous.ms;stateIndex=(stateIndex+1)%states.length;
  comingFromFade=Boolean(previous.fade);draw();
 }
 paint();
 frame=requestAnimationFrame(tick);
}
function schedule(){
 if(frame!==null)cancelAnimationFrame(frame);
 frame=null;lastWall=null;
 if(root.hidden)return;
 paint();
 if(!paused&&!document.hidden)frame=requestAnimationFrame(tick);
}

el('counterPlayback').onclick=()=>{paused=!paused;draw();schedule()};
el('counterSpeed').oninput=e=>{
 const next=[.25,.5,.75,1,1.25,1.5,2,3,4,6,8][Number(e.target.value)];if(next===undefined)return;
 rate=next;
 el('counterSpeedValue').textContent=rate+'×';
 e.target.setAttribute('aria-valuetext',rate+' times');
};
document.addEventListener('visibilitychange',schedule);
draw();
schedule();
})();
