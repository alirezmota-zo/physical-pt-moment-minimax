# Sharp statistical limits of partial-transpose moment measurements

**Lean supplement of 27 December 2026.** [A two-qubit collision and adaptive binary risk](formal/2026-12-27/README.md) gives the exact assumptions, conclusions and replay instructions. The manuscript and its archived proof files are unchanged.

**Ali Reza Motavalli** · independent researcher · [ORCID 0009-0002-7640-125X](https://orcid.org/0009-0002-7640-125X)

Unrefereed preprint, 25 December 2026. Revised 26 December 2026.

- [Read the paper (PDF)](PT-Moment.pdf)
- [LaTeX source](PT-Moment.tex)
- [Reproducibility archive](PT-Moment-reproducibility.zip)
- [Verification scope](VERIFICATION.md)
- [Checksums](SHA256SUMS) · [Citation](CITATION.cff)

## Abstract

Partial-transpose moments determine logarithmic negativity in finite dimension, but recovery becomes statistically singular near the state-space boundary. For fresh-copy binary cyclic-permutation tests with order-weighted copy cost, this paper obtains sharp minimax expected absolute error of order n^(-1/(2D-3)) for arbitrary mixed states of total dimension D, and n^(-1/(4r-6)) for pure states of maximum Schmidt rank r, with nontrivial bipartite dimensions. These lower bounds include adaptive unbounded-order tests, and the all-order exponents persist when retaining a full cyclic eigenphase. Even-only binary tests have a different mixed-state rate, n^(-1/(4D-5)) for D ≥ 6 and n^(-1/7) for two qubits. At positive-definite centers, partial-transpose nullity controls the local rate. The paper also derives calibrated binary readout-noise rates, including a pure rank-two adaptive exception, and exhibits open regions where physical negativity bounds differ strictly from signed spectral relaxations. Explicit polynomial estimators require no nonconvex physical-law fit.

The results are specific to the stated measurement architectures, not unrestricted quantum measurements. Rates are for fixed finite dimensions and, where relevant, fixed known nonzero calibration. No sharp even-only local rate is claimed for nullity 1 or 2. Retaining the eigenphase is not equivalent to even-only binary sampling.

## Reproducibility

The archive includes the exact manuscript source, three standalone Python standard-library rational checks, four finite Lean modules, their compiler and native kernel replay receipts, and replay instructions. Lean 4.34.1 and Mathlib are pinned in the verification note. Nineteen printed principal declarations have standard axiom inventories. The written analytic, physical-state and statistical proofs are not end-to-end Lean verified.

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

OpenAI ChatGPT assisted with mathematical development, formalization, computation and drafting. In the original study, Google Gemini assisted with mathematical critique and refinement. The preprint has not undergone journal peer review.

**Keywords:** quantum entanglement; logarithmic negativity; partial-transpose moments; cyclic permutations; quantum measurement; minimax estimation; rare outcomes; statistical inverse problems; physical moment constraints.

Original manuscript and accompanying proof sources: CC BY 4.0. Third-party materials and dependencies retain their licenses.

## Revision of 26 December 2026

[Scott Schubr, version 4, Proposition 3, page 5](https://research.luminaryoddities.org/LO-2026-0200/v/4/files/Optimal_Moment_Order_NPT_Ed4.pdf#page=5) gives separable and NPT states matching through moment D−1. The theorem now cites this result directly. Its statistical construction uses strictly positive density matrices approaching the same pure product, with a logarithmic negativity gap of order t and an order-D moment gap of order t^(D−1).

The theorem statements and Lean sources are unchanged. The accompanying receipts document the original checks. The editorial revision was prepared with OpenAI Codex.
