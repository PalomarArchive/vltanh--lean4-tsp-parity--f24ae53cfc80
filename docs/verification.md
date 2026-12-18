# Verification

## Lean

Run the checks from the repository root with Elan, Python 3 and bubblewrap on Linux. The [toolchain](../lean-toolchain) and [Lake manifest](../lake-manifest.json) pin Lean and Mathlib to `v4.36.0`.

| Command | Check |
| --- | --- |
| `lake exe cache get` | Fetch the pinned Mathlib build cache. |
| `lake build` | Compile the proof library and Palomar modules. |
| `bash scripts/check.sh` | Recompute the integer bounds, profile counts and interval tables. Scan the library and Solution for proof placeholders. |
| `lake env lean scripts/Audit.lean` | Check axiom dependencies of all library and Solution declarations and write `.lake/route_deps.tsv`. |
| `python3 scripts/check_sync.py` | Compare proof citations with the recorded dependencies. Check comparison targets, reduced factors, decimals and percentage gaps. |
| `lake env lake comparator --config=Palomar/comparator.json` | Compare statements and replay the proofs with Lean and NanoDa. |

The audit and Comparator permit `propext`, `Classical.choice` and `Quot.sound`. The [Challenge](../Palomar/Challenge.lean) imports Mathlib and uses `sorry` for the comparison targets. The [Solution](../Palomar/Solution.lean) imports the proof library. The [result map](results.md) distinguishes the explicit metric construction from the transfer theorem with realization hypotheses.

## Palomar

| Field | Value |
| --- | --- |
| Project root | `.` |
| Comparator configuration | [Palomar/comparator.json](../Palomar/comparator.json) |
| Formalization metadata | [Palomar/formalization.yaml](../Palomar/formalization.yaml) |
| Statement module | `Palomar.Challenge` |
| Proof module | `Palomar.Solution` |

The hosted preflight checks a publicly accessible commit of [vltanh/lean4-tsp-approximation-hardness](https://github.com/vltanh/lean4-tsp-approximation-hardness). The manual workflow runs the pinned verifier in full mode. [Preflight workflow](../.github/workflows/palomar-preflight.yml) · [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/caa497978142027688f3644be6a876fc0a797180)
