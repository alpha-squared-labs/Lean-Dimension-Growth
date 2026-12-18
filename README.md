# The dimension growth conjecture in degree three

Joint work with Chunhui Liu

[Paper (arXiv:2612.12301)](https://arxiv.org/abs/2612.12301)

## The result

Fix a number field $K$, an ambient projective dimension $N$, and a degree $\delta\ge 3$. There is a constant $C_{K,N,\delta}>0$ such that every integral closed subvariety $X\subseteq\mathbf{P}^N_K$ of degree $\delta$ satisfies

$$
\lvert\lbrace P\in X(K)\mid H_K(P)\le B\rbrace\rvert
\le C_{K,N,\delta}\thinspace B^{\dim X}.
$$

The same constant works in every dimension and is independent of the defining equations of $X$. The relative multiplicative height is $H_K(P)=H_{\mathrm{abs}}(P)^{[K:\mathbf{Q}]}$, where $H_{\mathrm{abs}}$ is the absolute multiplicative Weil height. Integrality means that $X$ is reduced and irreducible over $K$. The bound also covers varieties that become reducible over an algebraic closure of $K$.

Import `DimensionGrowth` to use `DimensionGrowth.Result.sharpDimensionGrowth`. The Lean statement represents $X$ by its homogeneous prime ideal and uses the Hilbert polynomial of its homogeneous coordinate ring to specify its dimension and degree. It proves both finiteness of the point set and the displayed bound. [Public import](DimensionGrowth.lean) · [Definitions](DimensionGrowth/Geometry.lean) · [Sharp statement](DimensionGrowth/Sharp/Statements.lean#L49) · [Sharp theorem](DimensionGrowth/Sharp/SharpDimensionGrowth.lean#L43)

The estimate with an $\varepsilon$ loss also covers degree two. For every $\delta\ge 2$ and $\varepsilon>0$, `DimensionGrowth.Result.dimensionGrowth` gives the bound $C_{K,N,\delta,\varepsilon}\thinspace B^{\dim X+\varepsilon}$. [Statement](DimensionGrowth/Statements/Cubics.lean#L11) · [Theorem](DimensionGrowth/Results.lean#L1610)

## Verify in Lean

With `elan` and Git installed, run the commands below from the repository root. The project pins Lean 4.37.0-rc1 and the Mathlib revision, and includes the required Stacks and TauCeti modules. Fetch Mathlib's compiled cache first. [Toolchain](lean-toolchain) · [Dependency lockfile](lake-manifest.json)

```sh
lake exe cache get
```

A Git checkout can also reuse cached outputs for the bundled Stacks package and for DimensionGrowth, including its TauCeti modules. For each cache, Lake starts at `HEAD` and checks up to 100 commits in the local repository history for the first published index. [Cache service configuration](lake-cache.toml)

```sh
LAKE_CONFIG="$PWD/lake-cache.toml" lake cache get \
  --service lean-public --package Stacks \
  --scope lean-dimension-growth/stacks/v4.37.0-rc1/linux-x86_64
LAKE_CONFIG="$PWD/lake-cache.toml" lake cache get \
  --service lean-public \
  --scope lean-dimension-growth/v4.37.0-rc1/linux-x86_64
```

Run the build even if either cache is unavailable. Lake reuses outputs with matching inputs and compiles the remaining modules.

```sh
lake build DimensionGrowth
```

After the build, run this check in a POSIX-compatible shell to display both theorems, their quantified statements, and their axiom dependencies.

```sh
lake env lean --stdin <<'LEAN'
module

import DimensionGrowth

#check DimensionGrowth.Result.sharpDimensionGrowth
#print DimensionGrowth.Claim.sharpDimensionGrowth
#print axioms DimensionGrowth.Result.sharpDimensionGrowth

#check DimensionGrowth.Result.dimensionGrowth
#print DimensionGrowth.Claim.dimensionGrowth
#print axioms DimensionGrowth.Result.dimensionGrowth
LEAN
```

Both theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Acknowledgments

We thank the Lean 4 developers for the proof assistant and the Mathlib contributors for the mathematical library, particularly its theory of heights over number fields. [Lean 4](https://github.com/leanprover/lean4) · [Mathlib](https://github.com/leanprover-community/mathlib4)

The proof uses étale cohomology from AxiomMath’s Lean formalization of the Stacks Project, and commutative algebra and projective heights from TauCeti. We thank their contributors and the authors of the earlier formalizations they credit. In particular, TauCeti’s proof of Northcott’s finiteness theorem for projective space adapts a proof by Ralf Stephan in Subspace-Theorems. [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) · [TauCeti](https://github.com/TauCetiProject/TauCeti) · [Subspace-Theorems](https://github.com/rwst/Subspace-Theorems)

## License

The Lean code is licensed under the Apache License 2.0. [License](LICENSE) · [Third-party sources and licenses](DimensionGrowth/External/README.md)

## Contact

For questions about the mathematics or the Lean formalization, email [math-research@alphasquaredlabs.ai](mailto:math-research@alphasquaredlabs.ai).
