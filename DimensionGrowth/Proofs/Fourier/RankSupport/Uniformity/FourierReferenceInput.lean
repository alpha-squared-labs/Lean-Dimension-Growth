/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOpenAssembly
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformSelectedGraphOpens

/-! All four parts of the Fourier input on the common étale realization. -/
public section
namespace DimensionGrowth.Fourier

/-- The original selected cohomology supplies uniform strata for the same realization as the
support bound, geometric Fourier transform and curve formula.

The four clauses use this realization over finite fields of odd characteristic. The uniformity
proof constructs principal opens of bounded degree on which the signed compact cohomology of
bounded phases is lisse in every degree and uses induction on their complements. The quantitative
sheaf estimates in the cited work cover more general complexes.

A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers* (1982), §4.1, especially 4.1.2. G. Laumon,
*Transformation de Fourier, constantes d’équations fonctionnelles et conjecture de Weil* (1987),
Theorem 1.3.2.3 and Corollary 1.3.2.4. W. Sawin, A. Forey, J. Fresán and E. Kowalski,
*Quantitative sheaf theory* (2023), Theorem 6.8, Propositions 6.21 and 6.24, Lemma 6.26, Corollary
7.7 and Notation and conventions (numbering of arXiv:2101.00635). -/
theorem referenceEtale_fourier : Claim.perverseFourierInput referenceEtale :=
  referenceEtale_selectedComponentFourier (uniformSelectedGraphOpens geometricCoefficientEmbedding)

end DimensionGrowth.Fourier
