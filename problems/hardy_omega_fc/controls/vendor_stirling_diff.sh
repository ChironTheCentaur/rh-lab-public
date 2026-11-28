#!/usr/bin/env bash
# Binds HardyOmegaFC/Vendor/HeatFlowStirling.lean to its source at a pinned rh-lab commit.
# Expected: the vendored file equals the source with exactly the `namespace`/`end` lines renamed
#   DbnConverse.HeatFlow.Stirling -> HardyOmegaFC.Vendor.Stirling.
# Usage: bash controls/vendor_stirling_diff.sh [vendored-file]   (default: the shipped one)
# Self-test: bash controls/vendor_stirling_diff.sh --selftest   (plants a one-character change; must report FAIL)
set -u
PIN=a0249069
SRC=problems/dbn_converse/DbnConverse/HeatFlowStirling.lean
HERE="$(cd "$(dirname "$0")/.." && pwd)"
ROOT="$(git -C "$HERE" rev-parse --show-toplevel)"
check() {
  local vend="$1" exp
  exp="$(mktemp)"
  git -C "$ROOT" show "$PIN:$SRC" > "$exp" || { echo "FAIL: cannot read $PIN:$SRC"; return 1; }
  local nsrc
  nsrc=$(grep -c '^\(namespace\|end\) DbnConverse.HeatFlow.Stirling$' "$exp")
  [ "$nsrc" = 2 ] || { echo "FAIL: source has $nsrc namespace/end lines, expected 2"; return 1; }
  sed -i 's/^namespace DbnConverse.HeatFlow.Stirling$/namespace HardyOmegaFC.Vendor.Stirling/; s/^end DbnConverse.HeatFlow.Stirling$/end HardyOmegaFC.Vendor.Stirling/' "$exp"
  local a b
  a=$(sha256sum < "$exp" | cut -d' ' -f1); b=$(sha256sum < "$vend" | cut -d' ' -f1)
  echo "expected sha256 $a"; echo "vendored sha256 $b  ($vend)"
  if [ "$a" = "$b" ] && cmp -s "$exp" "$vend"; then echo "PASS: vendored file = $PIN:$SRC with namespace renamed"; rm -f "$exp"; return 0
  else diff "$exp" "$vend" | head -10; echo "FAIL: vendored file differs from $PIN:$SRC"; rm -f "$exp"; return 1; fi
}
VEND="$HERE/HardyOmegaFC/Vendor/HeatFlowStirling.lean"
if [ "${1:-}" = "--selftest" ]; then
  p="$(mktemp)"; sed 's/1 \/ (12 \* (|z.im| - 1))/1 \/ (13 * (|z.im| - 1))/' "$VEND" > "$p"
  cmp -s "$p" "$VEND" && { echo "SELFTEST BROKEN: plant changed nothing"; exit 2; }
  if check "$p" > /dev/null; then echo "SELFTEST FAIL: planted change passed"; rm -f "$p"; exit 1
  else echo "SELFTEST OK: planted change (12 -> 13 in theta bound) reported FAIL"; rm -f "$p"; fi
  check "$VEND"; exit $?
fi
check "${1:-$VEND}"
