#!/usr/bin/env bash
# Snapshot base-run manifests once; later planners still read fresh current-run manifests.
set -euo pipefail

die() { printf '%s\n' "$*" >&2; exit 1; }
[[ $# -ge 3 ]] || die 'usage: base-manifests.sh fetch|restore SNAPSHOT MANIFESTS [BASE_RUN ...]'
mode=$1
snapshot=$2
manifests=$3
shift 3
for run in "$@"; do
  [[ $run =~ ^[0-9]+$ ]] || die 'Invalid base run ID.'
done

index() { printf 'b%03d' "$1"; }
root_marker() { printf '%s\n' base-manifests-v1 "$@"; }
manifest_count() { find "$1" -type f -name '*.json' -printf '.' | wc -c; }

case "$mode" in
  fetch)
    [[ ! -e $snapshot ]] || die 'Base manifest snapshot destination already exists.'
    work=$(mktemp -d "$snapshot.incomplete.XXXXXXXX")
    trap 'rm -rf -- "$work"' EXIT
    i=0
    for run in "$@"; do
      i=$((i + 1))
      dir="$work/$(index "$i")"
      mkdir -p "$dir"
      if output=$(LC_ALL=C GH_NO_UPDATE_NOTIFIER=1 gh run download "$run" \
          --repo "${GITHUB_REPOSITORY:?}" --pattern 'man-*' --dir "$dir" 2>&1); then
        :
      else
        case "$output" in
          *'HTTP 403'*)
            die "Base run $run: GitHub returned HTTP 403 (access or rate limit); stopping without a snapshot." ;;
          *'HTTP 429'*)
            die "Base run $run: GitHub returned HTTP 429 (rate limit); stopping without a snapshot." ;;
          'no valid artifacts found to download'|'no artifact matches any of the names or patterns provided')
            echo "Base run $run has no downloadable manifests." ;;
          *)
            die "Base run $run: manifest download failed; stopping without a snapshot." ;;
        esac
      fi
      printf '%s\n' "$run" "$(manifest_count "$dir")" > "$dir/READY"
    done
    root_marker "$@" > "$work/READY"
    mv -- "$work" "$snapshot"
    ;;
  restore)
    ;;
  *) die 'Unknown base manifest snapshot mode.' ;;
esac

# Check the same ordered base list and expected files before making any available.
cmp -s "$snapshot/READY" <(root_marker "$@") ||
  die 'Base manifest snapshot is missing or does not match the ordered base runs.'
i=0
for run in "$@"; do
  i=$((i + 1))
  dir="$snapshot/$(index "$i")"
  [[ -f $dir/READY ]] && cmp -s "$dir/READY" <(printf '%s\n' "$run" "$(manifest_count "$dir")") ||
    die "Base manifest snapshot is incomplete or invalid for run $run."
done

mkdir -p "$manifests"
i=0
for run in "$@"; do
  i=$((i + 1))
  dir=$(index "$i")
  [[ ! -e $manifests/$dir ]] || die "Manifest destination already contains $dir."
  cp -a -- "$snapshot/$dir" "$manifests/$dir"
done
