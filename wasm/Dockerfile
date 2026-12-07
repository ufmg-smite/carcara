# syntax=docker/dockerfile:1
# Reproducible WebAssembly build of Carcara: GMP compiled with emcc, then wasm/build.sh, then the
# smoke test (wasm/test.mjs). From the repository root:
#   docker build -f wasm/Dockerfile --target dist -o wasm/dist .
# writes carcara.js, carcara.wasm and the licence texts to wasm/dist. A Git URL works as the context
# too, e.g. https://github.com/ufmg-smite/carcara.git#<commit>.
FROM emscripten/emsdk:6.0.8 AS build

ARG GMP_VERSION=6.3.0
ARG GMP_SHA256=a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898
# Matches rust-toolchain.toml (1.93), pinned to its latest patch release
ARG RUST_VERSION=1.93.1
ARG RUSTUP_VERSION=1.28.2
ARG RUSTUP_SHA256=20a06e644b0d9bd2fbdbfd52d42540bdde820ea7df86e92e533c073da0cdd43c
ARG PROFILE=release-lto

RUN apt-get update && apt-get install -y --no-install-recommends m4 xz-utils \
    && rm -rf /var/lib/apt/lists/*

# Rust with the emscripten target. RUSTUP_TOOLCHAIN overrides rust-toolchain.toml, which would
# otherwise make rustup download a second toolchain without the target.
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo PATH=/opt/cargo/bin:$PATH RUSTUP_TOOLCHAIN=${RUST_VERSION}
RUN curl -fsSL -o /tmp/rustup-init "https://static.rust-lang.org/rustup/archive/${RUSTUP_VERSION}/x86_64-unknown-linux-gnu/rustup-init" \
    && echo "${RUSTUP_SHA256}  /tmp/rustup-init" | sha256sum -c - \
    && chmod +x /tmp/rustup-init \
    && /tmp/rustup-init -y --profile minimal --default-toolchain "${RUST_VERSION}" --target wasm32-unknown-emscripten \
    && rm /tmp/rustup-init \
    && rustc --version && cargo --version

# GMP: static, no assembly
WORKDIR /build/gmp
RUN curl -fsSL -o gmp.tar.xz "https://ftp.gnu.org/gnu/gmp/gmp-${GMP_VERSION}.tar.xz" \
    && echo "${GMP_SHA256}  gmp.tar.xz" | sha256sum -c - \
    && tar xJf gmp.tar.xz --strip-components=1 \
    && emconfigure ./configure --host=none --disable-assembly --enable-static --disable-shared \
         --prefix=/opt/gmp CFLAGS="-O2" \
    && emmake make -j"$(nproc)" && emmake make install

WORKDIR /build/carcara
COPY . .
# The cargo registry and target directory are build caches only; the artifacts are copied out in
# the same RUN. chmod: checkouts on Windows or with core.fileMode=false lose the executable bit.
RUN --mount=type=cache,target=/opt/cargo/registry \
    --mount=type=cache,target=/opt/cargo/git \
    --mount=type=cache,target=/build/carcara/target \
    chmod +x wasm/*.sh \
    && GMP_WASM_PREFIX=/opt/gmp PROFILE="${PROFILE}" OUT=/out wasm/build.sh --locked

# Licence texts shipped next to the binaries: Carcara (Apache-2.0) and GMP (LGPLv3 / GPLv2)
RUN cp LICENSE /out/LICENSE-Carcara.txt \
    && for f in COPYING COPYING.LESSERv3 COPYINGv2 COPYINGv3; do cp /build/gmp/$f /out/GMP-$f.txt; done

FROM build AS test
RUN node wasm/test.mjs /out

# dist copies from the test stage, so every dist build is smoke tested
FROM scratch AS dist
COPY --from=test /out/ /
