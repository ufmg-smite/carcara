// Smoke test of a WebAssembly build: checks a valid and an invalid proof with the module built by
// wasm/build.sh, each in a fresh instance.
//   node wasm/test.mjs [DIR]    DIR holds carcara.js and carcara.wasm
//                               (default: target/wasm32-unknown-emscripten/release-lto)
import { createRequire } from 'node:module';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const dir = resolve(process.argv[2] ?? join(root, 'target/wasm32-unknown-emscripten/release-lto'));
const createCarcara = createRequire(import.meta.url)(join(dir, 'carcara.js'));

async function check(proof) {
  let stdout = '';
  let stderr = '';
  const m = await createCarcara({
    // The glue asks for the wasm file under its link name (with a hash); it is shipped as carcara.wasm
    locateFile: (p) => join(dir, p.endsWith('.wasm') ? 'carcara.wasm' : p),
    print: (l) => { stdout += l + '\n'; },
    printErr: (l) => { stderr += l + '\n'; },
  });
  m.FS.writeFile('/problem.smt2', '(set-logic QF_UF)\n(declare-const p Bool)\n(assert p)\n(assert (not p))\n(check-sat)\n');
  m.FS.writeFile('/proof.alethe', proof);
  let code;
  try {
    code = m.callMain(['--no-color', 'check', '/proof.alethe', '/problem.smt2']) ?? 0;
  } catch (e) {
    // With EXIT_RUNTIME=1, exit(n) is thrown as an ExitStatus
    if (typeof e?.status !== 'number') throw e;
    code = e.status;
  }
  return { code, stdout, stderr };
}

let failed = false;
function expect(name, r, ok) {
  console.log(`${ok ? 'ok  ' : 'FAIL'} ${name}: exit ${r.code}, stdout ${JSON.stringify(r.stdout.trim())}`);
  if (!ok) {
    console.log(r.stderr);
    failed = true;
  }
}

const valid = await check('(assume h1 p)\n(assume h2 (not p))\n(step t1 (cl) :rule resolution :premises (h1 h2))\n');
expect('valid proof', valid, valid.code === 0 && valid.stdout.trim() === 'valid');

const invalid = await check('(assume h1 p)\n(assume h2 (not p))\n(step t1 (cl p) :rule resolution :premises (h1 h2))\n');
expect('invalid proof', invalid, invalid.code !== 0 && invalid.stdout.trim() !== 'valid');

process.exit(failed ? 1 : 0);
