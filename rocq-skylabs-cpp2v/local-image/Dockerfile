ARG BASE_IMAGE=ubuntu:26.04
FROM ${BASE_IMAGE} AS builder
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update \
 && apt-get install --yes --no-install-recommends \
      build-essential clang-22 cmake libclang-22-dev llvm-22-dev ninja-build \
 && rm -rf /var/lib/apt/lists/*
COPY . /src/cpp2v
RUN cmake -S /src/cpp2v -B /tmp/cpp2v-build -G Ninja \
      -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_COMPILER=cc -DCMAKE_CXX_COMPILER=clang++-22 \
      -DCMAKE_CXX_FLAGS_RELEASE="-O1 -DNDEBUG" \
      -DClang_DIR=/usr/lib/llvm-22/lib/cmake/clang -DLLVM_DIR=/usr/lib/llvm-22/lib/cmake/llvm \
 && cmake --build /tmp/cpp2v-build --target cpp2v --parallel 4

FROM ${BASE_IMAGE} AS basic
ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update \
 && apt-get install --yes --no-install-recommends build-essential clang-22 \
 && ln -s /usr/bin/clang-22 /usr/local/bin/clang \
 && ln -s /usr/bin/clang++-22 /usr/local/bin/clang++ \
 && rm -rf /var/lib/apt/lists/*

FROM basic
COPY --from=builder /tmp/cpp2v-build/cpp2v /usr/local/bin/cpp2v
