#!/usr/bin/env bash
# Independent replay only. See STATUS.md for the clean-checkout setup and trust requirements.
set -euo pipefail
cd "$(dirname "$0")/.."

die() { printf '%s\n' "$*" >&2; exit 1; }

[[ $# == 0 ]] || die 'usage: scripts/check-comparator.sh'
[[ $EUID != 0 ]] || die 'Run Comparator as an unprivileged user.'
git diff --quiet HEAD -- || die 'Use a fresh checkout of a committed revision.'
[[ ! -e .lake/build ]] || die 'Local build artifacts found. Use a fresh checkout, not the local-replay checkout.'

tool() {
  local bin
  bin=$(type -P "$1") && [[ $bin == /* && -x $bin ]] ||
    die "Put a trusted $1 executable (with an absolute PATH entry) on PATH."
  printf '%s\n' "$bin"
}

# A successful unit start alone does not establish that the restriction is enforced.
# Test it without loading any project code. There is deliberately no fallback.
runner=$(tool systemd-run)
python=$(tool python3)
guard=(--user --wait --pipe --property=RestrictAddressFamilies=~AF_UNIX)
"$runner" "${guard[@]}" -- "$python" -I -c '
import errno, socket
try:
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM):
        pass
except OSError as e:
    if e.errno not in (errno.EAFNOSUPPORT, errno.EPERM, errno.EACCES):
        raise
else:
    raise SystemExit("AF_UNIX socket creation was not denied")
' || die 'The protected systemd user unit could not enforce the guard. Independent Comparator not started.'

lake=$(tool lake)
lean=$(tool lean)
comparator=$(tool comparator)
landrun=$(tool landrun)
exporter=$(tool lean4export)

requested=$(cat lean-toolchain)
version=$("$lean" --version)
case "$requested:$version" in
  leanprover/lean4:v*:"Lean (version ${requested#leanprover/lean4:v},"*) ;;
  *) die "Expected $requested; found $version." ;;
esac
printf 'Source commit: %s\n' "$(git rev-parse HEAD)"
printf 'Requested Lean toolchain: %s\n' "$requested"
printf 'Running Lean: %s\n' "$version"
printf 'Linux: %s\n' "$(uname -r)"
sha256sum lakefile.lean ComparatorChallenges/BSD.{lean,json} "$lean" "$lake" "$comparator" "$landrun" "$exporter"

"$runner" "${guard[@]}" --working-directory="$PWD" \
  --setenv=PATH="$PATH" --setenv=COMPARATOR_LANDRUN="$landrun" \
  --setenv=COMPARATOR_LEAN4EXPORT="$exporter" \
  -- "$lake" env "$comparator" ComparatorChallenges/BSD.json
printf '%s\n' 'Independent Comparator exited successfully.'
