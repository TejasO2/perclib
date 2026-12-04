#!/usr/bin/env bash
# Kernel replay of every library module (D-29), run by LEAD after `lake build`.
#
#   scripts/kernel_replay.sh
#
# Replays each module of PercLib through the independent checker shipped with the
# pinned toolchain (`leanchecker`), one module per process. The checker of Lean v4.36.0
# segfaults (exit 139, no output) whenever it is given two or more modules in one
# invocation, and `leanchecker PercLib` replays all modules in one process and needs
# more than 15 GB; a single module is replayed in a few seconds with little memory.
# Exits non-zero on the first module the checker rejects.
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t modules < <(find PercLib -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
total=${#modules[@]}
for ((i = 0; i < total; i++)); do
  # A module name is matched as a prefix, so a parent module also replays its children;
  # the overlap is small. The root PercLib.lean only imports and is not replayed alone.
  lake env leanchecker "${modules[i]}"
  echo "replayed $((i + 1))/$total"
done
echo "Kernel replay passed: $total modules."
