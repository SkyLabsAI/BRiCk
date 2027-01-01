ARG BASE_IMAGE=skylabsai/fm-releases:fm-release-nightly
FROM ${BASE_IMAGE} AS builder
USER root
COPY . /src/cpp2v
RUN cmake -S /src/cpp2v -B /tmp/cpp2v-build -G Ninja \
      -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_COMPILER=cc -DCMAKE_CXX_COMPILER=clang++ \
      -DCMAKE_CXX_FLAGS_RELEASE="-O1 -DNDEBUG" \
      -DClang_DIR=/usr/lib/llvm-22/lib/cmake/clang -DLLVM_DIR=/usr/lib/llvm-22/lib/cmake/llvm \
 && cmake --build /tmp/cpp2v-build --target cpp2v --parallel 4

FROM ${BASE_IMAGE}
COPY --from=builder /tmp/cpp2v-build/cpp2v /opt/skylabs/opam/main/bin/cpp2v
