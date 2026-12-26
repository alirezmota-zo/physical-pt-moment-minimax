# A two-qubit collision and adaptive binary risk

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

The four-dimensional construction gives strictly positive trace-one states approaching the same product limit, one PPT and one NPT. Their partial-transpose moments agree below order four. The fourth-moment contrast is 2t³/5. The risk bound is n^(−1/5)/8,000,000 for the specified spectral logarithm under finite randomized adaptive binary trees of cost at most n.

## Scope

The target is defined using the exhibited characteristic roots. The identification with an operator trace norm for general states, unrestricted randomization, higher dimensions, upper bounds and other readouts remain separate.

The files `NewtonConstantCollision.lean` reproduce the published dependencies byte for byte.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 40 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in NewtonConstantCollision AdaptiveBinary QubitCollision QubitRates
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v QubitRates
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
