# A two-qubit collision and adaptive binary risk

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

The four-dimensional construction gives strictly positive trace-one states approaching the same product limit, one PPT and one NPT. Their partial-transpose moments agree below order four. The fourth-moment contrast is 2t³/5. The risk bound is n^(−1/5)/8,000,000 for the logarithmic negativity under finite randomized adaptive binary trees of cost at most n.

## Scope

For every two-qubit Hermitian trace-one matrix, `log_negativity_eq` identifies the natural logarithm of the trace norm of the partial transpose with log(1 + 2𝒩), where 𝒩 is the sum of the negative parts of its eigenvalues. Here `CFC.abs` is the positive operator absolute value. For each collision witness `spectral_log_eq` identifies this target with the earlier formula from characteristic roots, including multiplicities. The theorem `log_trace_lower` transfers the lower bound to that operator expression for every positive integer budget n.

The lower bound permits all admissible moment orders at every node, subject to the copy budget and a finite random seed. Unrestricted randomization, higher dimensions, upper bounds and other readouts remain separate.

The file `NewtonConstantCollision.lean` reproduces the published dependency byte for byte.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build including `Mathlib.Analysis.Matrix.Order` and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 46 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in NewtonConstantCollision AdaptiveBinary QubitCollision QubitRates QubitTrace
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v QubitTrace
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
