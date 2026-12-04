#!/usr/bin/env bash
# Kernel replay of every library module (D-29), run by LEAD after `lake build`.
#
#   scripts/kernel_replay.sh
#
# Replays each module of PercLib through the Lean kernel, one module per process, with
# scripts/ReplayExact.lean: the replay of the `leanchecker` that ships with the pinned
# toolchain, restricted to exactly the named module. `leanchecker` itself matches a module
# name as a prefix and replays all matches in parallel, so a parent module together with
# its children, like any two modules, segfaults (exit 139, no output) in Lean v4.36.0;
# replaying all modules in one process needs more than 15 GB. One module takes a few
# seconds and little memory. Exits non-zero on the first module the kernel rejects.
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t modules < <(find PercLib -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort)
[ "${#modules[@]}" -gt 0 ] || { echo "Kernel replay: no modules found" >&2; exit 1; }
total=${#modules[@]}
for ((i = 0; i < total; i++)); do
  # The root PercLib.lean only imports and is not replayed alone.
  lake env lean --run scripts/ReplayExact.lean "${modules[i]}"
  echo "replayed $((i + 1))/$total"
done
echo "Kernel replay passed: $total modules."
