#!/usr/bin/env bash
set -euo pipefail

prune_after_days=$1
current_id=$2
[[ $prune_after_days =~ ^[0-9]+$ ]] || {
    echo "cpp2v image pruner: retention days must be a non-negative integer" >&2
    exit 2
}
(( 10#$prune_after_days > 0 )) || exit 0
stale_after_minutes=$((10#$prune_after_days * 1440))
cache_root=${XDG_CACHE_HOME:-${HOME:+$HOME/.cache}}
[[ -n $cache_root ]] || exit 0
usage_dir=$cache_root/cpp2v-local-images/last-used
[[ -d $usage_dir ]] || exit 0

# Keep local cpp2v images used within the configured retention period. Images without a marker
# predate tracking and are left for the user to remove manually.
while IFS= read -r tag; do
    image_id=$(docker image inspect --format '{{.Id}}' "$tag") || continue
    [[ $image_id == "$current_id" ]] && continue
    marker=$usage_dir/${image_id#sha256:}
    [[ -f $marker ]] || continue
    if find "$marker" -type f -mmin "+$stale_after_minutes" -print -quit | grep -q .; then
        if [[ -n $(docker ps --quiet --filter "ancestor=$image_id") ]]; then
            continue
        fi
        docker image rm "$tag" >&2 || echo "cpp2v local image: could not remove unused image $tag" >&2
    fi
done < <(docker image ls --format '{{.Repository}}:{{.Tag}}' skylabs-cpp2v-local)
