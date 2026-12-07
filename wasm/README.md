# Carcara in WebAssembly

Carcara can be compiled to WebAssembly with Emscripten (target `wasm32-unknown-emscripten`), to check
and elaborate proofs in a browser or in Node. The Rust code is unchanged; the only build-specific part
is the `gmp-mpfr-sys` dependency in `Cargo.toml`, which applies to the Emscripten target only, so
`rug` links a GMP compiled with `emcc` instead of building GMP itself. Native builds are not affected.

## Building

With Docker, from the repository root (compiles GMP and Carcara, then runs the smoke test):

```
docker build -f wasm/Dockerfile --target dist -o wasm/dist .
```

This writes `carcara.js`, `carcara.wasm` and the licence texts to `wasm/dist`. Any Git URL can be the
build context, so other projects can build a given commit without cloning it:

```
docker build -f wasm/Dockerfile --target dist -o dist https://github.com/ufmg-smite/carcara.git#<commit>
```

Without Docker you need the [Emscripten SDK](https://emscripten.org/docs/getting_started/), Node, the
Rust target (`rustup target add wasm32-unknown-emscripten`) and a GMP built with `emcc` (see the
`Dockerfile` for the configure line). Then:

```
source /path/to/emsdk/emsdk_env.sh
GMP_WASM_PREFIX=/path/to/gmp OUT=wasm/dist wasm/build.sh
node wasm/test.mjs wasm/dist
```

`build.sh` also reads `PROFILE` (default `release-lto`), `STACK_SIZE` (default `8MB`) and
`EXTRA_LINK` (extra `emcc` link arguments), and passes its arguments on to `cargo build`.

## Using the module

The build is a modularized Emscripten module that runs the command-line interface. Each call to
`createCarcara` gives a fresh instance with an in-memory file system; use a new instance for each run
(the runtime is torn down when `main` returns).

```js
const m = await createCarcara({
  print: (line) => { /* stdout */ },
  printErr: (line) => { /* stderr */ },
  // The glue asks for the .wasm file under its link name, which has a hash in it
  locateFile: (path) => (path.endsWith('.wasm') ? 'carcara.wasm' : path),
});
m.FS.writeFile('/problem.smt2', problem);
m.FS.writeFile('/proof.alethe', proof);
let code;
try {
  code = m.callMain(['--no-color', 'check', '/proof.alethe', '/problem.smt2']);
} catch (e) {
  code = e.status; // exit(n) is thrown as an ExitStatus
}
```

Files that Carcara writes (e.g. `slice --sliced-output`) can be read back with `m.FS.readFile`
after `callMain` returns. In a browser, run it in a Web Worker so that the page does not freeze.

## Limitations

- **No external tools.** Browsers cannot start processes, so `--smt-solver`, `--sat-solver` and
  `--drat-checker` fail. `lia_generic` steps are left as holes.
- **No threads.** `--num-threads` greater than 1 and the `bench` command panic.
- **Memory** is limited to 4 GB (wasm32), and input files are copied into the in-memory file system.
- **Recursion depth.** The recursive parser hits the JavaScript engine's call stack sooner than the
  native one: terms nested more than about 900 levels deep fail in Chromium workers (about 1900 in
  Firefox, 2000 in Node). The error is a catchable `RangeError`, not memory corruption. The 8 MB
  Emscripten stack (the default 64 KB overflows silently on ordinary proofs) and
  `-sSTACK_OVERFLOW_CHECK=1` are set by `build.sh`.
