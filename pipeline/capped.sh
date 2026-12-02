#!/usr/bin/env bash
# Run a command under a hard memory cap so a runaway job is OOM-killed on its own
# instead of exhausting the (WSL) VM.   Usage:  MEM=3G pipeline/capped.sh <cmd> [args...]
set -euo pipefail
MEM="${MEM:-3G}"
if command -v systemd-run >/dev/null 2>&1 && systemd-run --user --scope -q true 2>/dev/null; then
  exec systemd-run --user --scope -q -p "MemoryMax=$MEM" -p MemorySwapMax=0 -- "$@"
fi
# Fallback: address-space limit (coarser, but still prevents taking the VM down).
num="${MEM%[GgMm]}"; unit="${MEM: -1}"
case "$unit" in G|g) kb=$((num * 1024 * 1024));; M|m) kb=$((num * 1024));; *) kb=$num;; esac
ulimit -v "$kb"
exec "$@"
