# NEXUS-PIT

Lean artifact accompanying Muhammed Kurt's [*Deterministic White-Box Identity Testing for Read-5 Arithmetic Formulas over the Rationals*](https://doi.org/10.5281/zenodo.24785564), preprint v1 (3 December 2026).

Can an explicitly given arithmetic formula be checked to compute the zero polynomial without expanding it or relying on random trials? The preprint presents a deterministic polynomial-time test over the rationals for each fixed read bound, including five occurrences per variable. The inputs are formula trees, not shared circuits. This is an asymptotic result, not a practical speed claim.

## What Lean checks

| Declaration (namespace `NexusPit.Formula`) | Role |
| --- | --- |
| `representation_hardness_set` | Structural theorem underlying the bound |
| `pitStd_correct` | Correctness of the decision function |
| `readK_iff_kStd` | Agreement of syntactic read bound and the implemented count |

The paper's bit-complexity analysis and simulation on a deterministic multitape Turing machine are written arguments; they are **not formalized here**. This is a research preprint, not a peer-reviewed result. Independent expert review is pending.

## Verify the artifact

On x86-64 Linux or an x86-64 Linux distribution under WSL, install Bash, Python 3, Git, curl, tar, zstd and sha256sum. Allow roughly 20 GB of space and 10 GB of RAM; internet access is required for the pinned release, dependencies and Mathlib cache. From the repository root:

```sh
bash verify-linux.sh --check-inputs
bash verify-linux.sh ../nexus-pit-run
```

The first command checks file integrity only. The second command requires that the output directory not exist. It downloads and verifies Lean 4.37.0-rc1, checks the pinned Mathlib revision (`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`), fetches its cache, and rebuilds the project modules. It does not rebuild Mathlib from source. To use an existing copy of the exact Linux release, set `NEXUSPIT_LEAN_ROOT` to its root directory.

The full verifier checks theorem statements and axioms, uses the Lean kernel and the independent Rust checker nanoda, and compares the exported proof closure against the recorded digest. It keeps the source unchanged and writes all logs to the output directory. The approximately 149 MB export and generated build files are not tracked.

A prior clean Linux reproduction checked 23,540 declarations with nanoda. Its byte-identical Windows/Linux export and the standard axioms seen in the audit are recorded in [the reproduction summary](reference/comparison.txt). This repository packages that same source snapshot. A source checksum passing is not a new kernel check.

## Cite

Muhammed Kurt. *Deterministic White-Box Identity Testing for Read-5 Arithmetic Formulas over the Rationals*. Zenodo, 2026. DOI: [10.5281/zenodo.24785564](https://doi.org/10.5281/zenodo.24785564).

## License

The code and verification files in this repository are available under the
[MIT License](LICENSE). The separate Zenodo preprint retains its existing
license. External dependencies are not redistributed here and retain their
own licenses.
