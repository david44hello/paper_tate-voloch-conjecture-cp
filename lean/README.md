# Lean proofs: steps of the proof of the Tate–Voloch conjecture over ℂ_p

This folder proves in Lean 4, with Lean's mathematical library, 24 steps of the paper's proofs. These are the deduction of the distance bound (1) from Theorem B; the sparse sequences and the unique primitive expression of §2.1; the scale estimates of Lemma 3.1 and §3.2; the lattice steps of Proposition 4.2; the depth bound of §5; the ghost-polynomial congruence of §6.1; the equality (16) of Lemma 6.2; the tower, torsion and locus steps of Proposition 6.3; (19), (20) and the period box of §7.1; and the algebraic independence, field automorphism and completion steps of §8.1. Each theorem states its hypotheses in full. One step takes Theorem 3.6(a) of Pink and Rössler as an explicit hypothesis. Theorems A and B themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 24 distinct declarations across 17 mapped rows (19 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
