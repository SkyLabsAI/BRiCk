#!/usr/bin/env bash
set -euo pipefail

source_dir=$1
dockerfile=$2
base_image=$3
platform=linux/amd64
inputs=(CMakeLists.txt include llvm-include src)

# The target tracks Docker state as well as file inputs. An image removed
# by Docker pruning must be rebuilt even when its sources haven't changed.
if ! docker image inspect --platform "$platform" "$base_image" >/dev/null 2>&1; then
    docker pull --platform "$platform" "$base_image" >&2
fi
base_id=$(docker image inspect --platform "$platform" --format '{{.Id}}' "$base_image")
key=$(
    {
        printf '%s\n' "$platform" "$base_id"
        shasum -a 256 < "$dockerfile"
        cd "$source_dir"
        find -L "${inputs[@]}" -type f -exec shasum -a 256 {} + | LC_ALL=C sort
    } | shasum -a 256 | cut -d ' ' -f 1
)
tag=skylabs-cpp2v-local:$key
# Docker can run the top-level ID directly, even when a platform-specific
# inspection returns a child ID that is only reachable through the index.
if ! image_id=$(docker image inspect --format '{{.Id}}' "$tag" 2>/dev/null); then
    context=$(mktemp -d)
    trap 'rm -rf -- "$context"' EXIT
    cp "$dockerfile" "$context/Dockerfile"
    for input in "${inputs[@]}"; do
        cp -RL "$source_dir/$input" "$context/"
    done
    docker build --platform "$platform" --pull=false \
        --build-arg "BASE_IMAGE=$base_image" --tag "$tag" \
        --file "$context/Dockerfile" "$context" >&2
    image_id=$(docker image inspect --format '{{.Id}}' "$tag")
fi
printf '%s\n' "$image_id"
