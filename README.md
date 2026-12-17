# Torsion Points Can't Sneak Up on Subvarieties: Tate–Voloch (1996) Conjecture Proved

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25319894](https://doi.org/10.5281/zenodo.25319894)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Torsion Points Can't Sneak Up on Subvarieties: Tate–Voloch (1996) Conjecture Proved*.

## Summary

We prove the Tate–Voloch conjecture for every semiabelian variety `G` over `ℂ_p`: for each closed subvariety `X ⊆ G`, there is a constant `c > 0` such that every torsion point `P` of `G` outside `X` satisfies `d(P, X) >= c`, with arbitrary reduction and torsion of arbitrary order. We show that the Zariski closure of every point in the Berkovich closure of torsion is a torsion coset, passing through Raynaud uniformization, the tilt of the multiplication-by-`p` tower, a multiscale separation theorem for inverse Frobenius iterates of compact modules, and specialization to the Manin–Mumford theorem.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/tate_voloch_conjecture_cp_v1.pdf` | Frozen `v1` manuscript PDF (14 pages) |
| `paper/tate_voloch_conjecture_cp.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`TateVolochCp`, `23` unconditional `PROVED` + `1` conditional `PROVED GIVEN` = `24` mapped declarations across `19` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`23` unconditional `PROVED` + `1` conditional `PROVED GIVEN` = `24` mapped declarations, `0` custom axioms; Theorems A and B kept in paper):** Key steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32` (with no assumption beyond stated hypotheses except Theorem 3.6(a) of Pink–Rössler in the final step of Proposition 6.3), including the deduction of (1) from Theorem B, sparse sequences and `x = F^h w` in Section 2.1, Lemma 3.1 scale estimates and Section 3.2 exponent trichotomy, Proposition 4.2 lattice steps, Lemma 6.2 `(16)` and Proposition 6.3 tower/torsion/locus steps, Section 7.1 `(19)`, `(20)` and bounded box, and Section 8.1 algebraic independence, field automorphism, and completion steps. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
