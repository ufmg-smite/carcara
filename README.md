# Carcara
Carcara is a proof checker and elaborator for SMT proofs in the [Alethe
format](https://alethe-proofs.github.io/specification.pdf).
A research paper describing Carcara has been [published at TACAS
2023](https://link.springer.com/chapter/10.1007/978-3-031-30823-9_19).

## Installation
Carcara is available on [crates.io](https://crates.io/crates/carcara). With Rust and Cargo 1.95 or
newer, you can install it by running:
```
cargo install --locked carcara
```
This builds Carcara and places the `carcara` binary in Cargo's binary directory (`~/.cargo/bin` by
default). A pre-built binary for x86-64 Linux (with glibc 2.28 or newer) is also available on the
[releases page](https://github.com/ufmg-smite/carcara/releases).

To build the latest development version, clone this repository and run `cargo build --release`, or
`cargo install --path .` to install it. You can also install it without cloning the repository:
```
cargo install --git https://github.com/ufmg-smite/carcara.git
```

Carcara can also be compiled to WebAssembly, to run in a browser or in Node. See
[`wasm/README.md`](wasm/README.md).

## Usage
To check a proof file with Carcara, use the `check` command, passing both the proof file and the
original SMT-LIB problem file:
```
carcara check example.smt2.alethe example.smt2
```

Besides checking a proof, Carcara is also capable of _proof elaboration_. You can elaborate a proof
file using the `elaborate` command:
```
carcara elaborate example.smt2.alethe example.smt2
```

For more information, see the [full documentation](https://ufmg-smite.github.io/carcara).
