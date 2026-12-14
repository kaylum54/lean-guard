// Replays media/demo.typescript (util-linux `script` recording) line by line into PNG frames, then ffmpeg makes the MP4s.
// The bytes shown are the recorded bytes in recorded order; only the pacing is set here (idle gaps cut, holds on key lines).
// Usage (Windows, from repo root): node media/render.mjs
import { readFileSync, writeFileSync, mkdirSync, rmSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { chromium } from 'file:///C:/Users/kaylu/Projects/coin-factory/brand-pack/node_modules/playwright/index.mjs';

const dir = 'C:/Users/kaylu/Projects/lean-guard/media';

// Classic `script -T` format: one "delay bytecount" pair per write; data starts after the header line.
function replay(ts, timing) {
  const buf = readFileSync(`${dir}/${ts}`);
  let pos = buf.indexOf(10) + 1, out = [];
  for (const row of readFileSync(`${dir}/${timing}`, 'utf8').trim().split('\n')) {
    const n = Number(row.split(' ')[1]);
    out.push(buf.subarray(pos, pos + n)); pos += n;
  }
  const rest = buf.subarray(pos).toString('utf8');
  if (!/^\nScript done on .*COMMAND_EXIT_CODE="0"/.test(rest)) throw new Error(`${ts}: unexpected tail ${JSON.stringify(rest.slice(0, 80))}`);
  return Buffer.concat(out).toString('utf8').replace(/\r/g, '');
}

const lines = replay('demo.typescript', 'timing.log').replace(/\n$/, '').split('\n');
if (/\x1b/.test(lines.join(''))) throw new Error('escape codes in demo output; renderer assumes plain text');

// Proof card: verbatim lines picked from the proof recording, in recorded order.
const proofText = replay('proof.typescript', 'proof-timing.log').split('\n').map((l) => l.replace(/^.*\x1b\[2K/, ''));
const pick = [/^\$ bash scripts\/build\.sh$/, /^Build completed successfully/, /^\$ bash scripts\/hygiene\.sh$/, /^hygiene: no sorry/, /^axiom census:/, /^\$ bash scripts\/loc\.sh$/, /^checker \(/, /^proofs \(/];
let from = 0;
const card = pick.map((re) => {
  const i = proofText.findIndex((l, j) => j >= from && re.test(l));
  if (i < 0) throw new Error(`proof line missing: ${re}`);
  from = i + 1; return proofText[i];
});

// Hold (seconds) after each line appears.
function hold(l) {
  if (l === '') return 0.2;
  if (l.startsWith('$ ')) return 1.2;
  if (l.startsWith('policy:')) return 4.5;
  if (l.startsWith('agent ')) return 0.8;
  if (l.startsWith('## Control')) return 1.6;
  if (l.startsWith('unguarded:')) return 5.5;
  if (l.startsWith('## Verdicts')) return 0.5;
  if (l.startsWith('## ')) return 1.0;
  if (l.includes('ACCEPT')) return 1.2;
  if (l.startsWith('signed and sent')) return 1.4;
  if (l.startsWith('friend balance')) return 3.0;
  if (l.includes('REJECT')) return 2.0;
  if (l.startsWith('- 5.')) return 2.5;
  if (l.startsWith('- ')) return 0.4;
  return 0.5;
}

// #t holds a whole number of rows so no line is cut at the top when it scrolls.
const page = (w, h, font) => {
  const lh = Math.round(font * 1.4), head = Math.round(font * 2.6), rows = Math.floor((h - head - 2 * font) / lh);
  return `<!doctype html><meta charset=utf-8><style>
  html,body{margin:0;background:#0d1117;width:${w}px;height:${h}px;overflow:hidden}
  body{font:${font}px/${lh}px 'Cascadia Mono',monospace;color:#e6edf3}
  header{height:${head}px;box-sizing:border-box;padding:0 ${font * 1.4}px;line-height:${head}px;color:#8b949e;border-bottom:2px solid #30363d}
  #t{height:${rows * lh}px;margin:${font}px ${font * 1.4}px;overflow:hidden;white-space:pre-wrap;overflow-wrap:anywhere}
  .h{color:#8b949e}.ok{color:#3fb950;font-weight:700}.no{color:#d29922;font-weight:700}.drain{color:#f85149;font-weight:700}
  #card{height:100%;display:flex;flex-direction:column;justify-content:center;font-size:1.1em;line-height:1.35}
  #card div{margin-bottom:${font * 0.45}px}#card .h{margin-top:${font * 0.6}px}
</style><header>lean-guard demo</header><div id=t></div>`;
};

const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;');
const fmt = (l) => {
  const e = esc(l);
  if (l.startsWith('unguarded:')) return `<span class=drain>${e}</span>`;
  if (l.startsWith('## ') || l.startsWith('# ') || l.startsWith('$ ')) return `<span class=h>${e}</span>`;
  return e.replace('ACCEPT', '<span class=ok>ACCEPT</span>').replace('REJECT', '<span class=no>REJECT</span>');
};

// shortcut: pinned to the installed headless shell build, which differs from that playwright copy's default; update if it moves.
const browser = await chromium.launch({ executablePath: 'C:/Users/kaylu/AppData/Local/ms-playwright/chromium_headless_shell-1254/chrome-headless-shell-win64/chrome-headless-shell.exe' });
for (const [name, w, h, font] of [['lean-guard-demo-1920x1080', 1920, 1080, 34], ['lean-guard-demo-1080x1350', 1080, 1350, 32]]) {
  const frames = `${dir}/frames-${name}`;
  rmSync(frames, { recursive: true, force: true }); mkdirSync(frames);
  const p = await browser.newPage({ viewport: { width: w, height: h } });
  await p.setContent(page(w, h, font));
  await p.evaluate(() => document.fonts.ready);
  const list = [];
  const shot = async (html, secs, scroll = true) => {
    await p.evaluate(([html, scroll]) => { const t = document.getElementById('t'); t.innerHTML = html; t.scrollTop = scroll ? t.scrollHeight : 0; }, [html, scroll]);
    const f = `${frames}/${String(list.length).padStart(3, '0')}.png`;
    await p.screenshot({ path: f });
    list.push(`file '${f}'\nduration ${secs}`);
  };
  for (let i = 0; i < lines.length; i++) await shot(lines.slice(0, i + 1).map(fmt).join('\n'), hold(lines[i]));
  await shot(`<div id=card>${card.map((l) => `<div${l.startsWith('$ ') ? ' class=h' : ''}>${esc(l)}</div>`).join('')}</div>`, 8, false);
  const total = list.reduce((s, e) => s + Number(e.split('duration ')[1]), 0).toFixed(2);
  list.push(list.at(-1).split('\n')[0]); // concat demuxer drops the last entry's duration unless a file follows it; -t trims the excess
  writeFileSync(`${frames}/list.txt`, list.join('\n') + '\n');
  await p.close();
  execFileSync('ffmpeg', ['-y', '-loglevel', 'error', '-f', 'concat', '-safe', '0', '-i', `${frames}/list.txt`,
    '-vf', 'fps=30,format=yuv420p', '-c:v', 'libx264', '-preset', 'slow', '-crf', '18', '-tune', 'stillimage',
    '-t', total, '-movflags', '+faststart', `${dir}/${name}.mp4`], { stdio: 'inherit' });
  console.log(`${name}.mp4`);
}
await browser.close();
