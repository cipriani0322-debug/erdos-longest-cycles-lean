# Longest cycles in sparse random graphs

A Lean 4 formalization of **Theorem 1.2** in *On Erdős’s conjecture on longest cycles in random graphs* by Hanzhi Bai and Xiaohan Wu.

[Statement](Proofs/Statement.lean) · [Main proof](Proofs/Theorem12.lean) · [Verification](Verify.lean)

The declaration `LongCycles.theorem12` proves `LongCycles.Theorem12` without any additional mathematical hypotheses. The universe parameter `u` allows the probability space to live in any universe.

```lean
import Theorem12

universe u
example : LongCycles.Theorem12.{u} := LongCycles.theorem12
```

## Reproduce the proof

Install Git and [elan](https://github.com/leanprover/elan). In a terminal at the repository root, run

```sh
lake exe cache get
lake --no-ansi --no-cache --wfail build
lake env lean Verify.lean
```

The first run needs network access to obtain the pinned toolchain, dependencies and mathlib build cache. The project uses Lean **4.35.0** and [mathlib v4.35.0](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The files [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) pin the versions used for this proof.

The build treats warnings as errors. [Verify.lean](Verify.lean) checks the type of the final theorem, prints its statement and key definitions, and checks the axiom report against the following expected output.

```text
'LongCycles.theorem12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Mathematical statement

For each fixed $c \ge 0$, consider either $G(n,c/n)$ or the uniform graph with $\lfloor cn/2\rfloor$ edges. Write $L$ and $P$ for the numbers of vertices in a longest cycle and a longest path. For both models the pair $(L/n,P/n)$ converges in probability to $(\phi(c),\phi(c))$ and converges almost surely under any coupling across graph sizes.

The same continuous function $\phi$ takes values in $[0,1)$, vanishes on $[0,1]$, and tends to $1$ at infinity. On every compact interval in $(1,\infty)$ its secant slopes have a positive lower bound and a finite upper bound.

In the Lean statement, `Both` encodes the two convergence assertions and `Profile` includes the slope bounds in `Slopes`. The laws need to agree only for sufficiently large graph sizes, so the conventions at small sizes do not affect the limit. The lemma `fixed_uniform` in [Transfer.lean](Proofs/Transfer.lean) identifies the fixed-edge law with the uniform distribution.

## Guide to the proof

The 80 modules in [Proofs](Proofs/) form the import closure of [Theorem12.lean](Proofs/Theorem12.lean). The formal proof uses an independent argument for local convergence based on finite-depth trees. Some intermediate modules state conditional results. The final proof supplies their inputs.

| Part | Where to start |
| --- | --- |
| Penalized path and cycle packings, concentration | [Penalty](Proofs/Penalty.lean), [Concentration](Proofs/Concentration.lean) |
| Finite matching states and the edge addition identity | [Ground](Proofs/Ground.lean), [Extension](Proofs/Extension.lean) |
| Two-root bounds and neighborhood exploration | [PairBound](Proofs/PairBound.lean), [Explore](Proofs/Explore.lean) |
| Poisson branching, joint convergence and the fixed point | [TreeLaw](Proofs/TreeLaw.lean), [AllTests](Proofs/AllTests.lean), [FixedLaw](Proofs/FixedLaw.lean) |
| Zero-temperature limit and interpolation | [ZeroTemp](Proofs/ZeroTemp.lean), [Interpolation](Proofs/Interpolation.lean) |
| Joining paths, transfer between models and convergence | [Assembly](Proofs/Assembly.lean), [Transfer](Proofs/Transfer.lean), [Conclusion](Proofs/Conclusion.lean) |
| Construction of the limiting law and final theorem | [TreeReduction](Proofs/TreeReduction.lean), [Theorem12](Proofs/Theorem12.lean) |

The Lean formalization was developed with assistance from ChatGPT and Codex.
