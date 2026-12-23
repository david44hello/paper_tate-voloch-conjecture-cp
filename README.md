# Torsion Points Can't Sneak Up on Subvarieties: Tate–Voloch (1996) Conjecture Proved

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/BMPWB.XYBOT  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25563315  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25319894  
**Hexagon:** https://hexagonmath.org/2612.03332  

## Summary

We prove the Tate–Voloch conjecture for every semiabelian variety `G` over `ℂ_p`: for each closed subvariety `X ⊆ G`, there is a constant `c > 0` such that every torsion point `P` of `G` outside `X` satisfies `d(P, X) >= c`, with arbitrary reduction and torsion of arbitrary order. We show that the Zariski closure of every point in the Berkovich closure of torsion is a torsion coset, passing through Raynaud uniformization, the tilt of the multiplication-by-`p` tower, a multiscale separation theorem for inverse Frobenius iterates of compact modules, and specialization to the Manin–Mumford theorem.

## Repository Contents

- `paper/tate_voloch_conjecture_cp_v2.pdf` — Frozen `v2` manuscript PDF (14 pages).
- `paper/tate_voloch_conjecture_cp_v2.tex` — Standalone public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_tate-voloch-conjecture-cp/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_tate-voloch-conjecture-cp/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_tate-voloch-conjecture-cp/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 15 of 24 checked statements are proved unconditionally (sparse sequences in Section 2.1, valuation-scale bounds in Lemma 3.1 and exponent trichotomy in Section 3.2, lattice steps in Proposition 4.2, ghost-polynomial congruences in Section 6.1, specialization stability in Proposition 6.3, period-box reductions in Section 7.1, and saturated-sublattice, completion, and unit-replacement steps in Section 8), and 9 (the final point-locus step of Proposition 6.3, together with the display 1 deduction in Section 1.1, the primitive-expression step in Section 2.1, depth growth in Section 5, the levelwise-stabilizer, uniform-stabilizer, and torsion-difference steps of Lemma 6.2 and Proposition 6.3, and the algebraic-independence and field-automorphism steps of Section 8.1) are proved from the torsion-closure stability hypothesis cited from Pink and Rossler, 2004, Theorem 3.6(a) for the first and, for the other eight, unformalized premises established in the paper's own text: projected-torsion discreteness and Theorem B in Section 1.1, formal-depth estimates in Section 2, the contraction recurrence after display 12 in Section 5, geometric Galois-action orbit premises in Lemma 6.2, and value-group rationality from Section 6.1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A and B, Raynaud uniformization, Berkovich spaces, perfectoid tilts, and the unformalized geometric steps of Sections 1–8 are not formalized as stated.

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:37:41 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
