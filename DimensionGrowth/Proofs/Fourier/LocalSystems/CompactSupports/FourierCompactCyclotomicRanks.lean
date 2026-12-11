/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCyclicBoundaryOrbits
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricDeckPeriod
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedDeckGenus
import all DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedDeckGenus
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierMovingBoundaryRanks
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveCyclotomicRanks

/-! Compact first cohomology of a punctured smooth proper curve carries equal
multiplicities at primitive weights of the same order in any odd cyclic action. -/
public noncomputable section
open AlgebraicGeometry Stacks.Curves CategoryTheory Module
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j] [Finite {x : X // x ∉ Set.range j}]
    {K S : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field S] [Finite S] [CharP S 2]
    (f : X ⟶ Spec (.of K)) [IsCurve K f] [Smooth f] [IsProper f] (b : X ≅ X)
    (pres : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j)
local instance compactCyclotomicBinaryAlgebra : Algebra (ZMod 2) S :=
  (ZMod.castHom (by decide : 2 ∣ 2) S).toAlgebra
local notation "T" => compactBinaryDeckEnd j b pres
local notation "U" => binaryOrdinaryFirstPullback b
local notation "orbits" n:arg => CompatiblePunctureOrbits (boundaryDeckPermutation j b pres) n

include f in
omit [Finite S] in
/-- Each boundary orbit contributes once precisely when its length is divisible
by the order of the nontrivial character. -/
theorem compactCyclotomicRank_eq_orbits_add_ordinary {m n : ℕ} (odd : Odd m)
    (period : (CategoryTheory.End.of b.hom)^m = 1) (hn : 1 < n) (dvd : n ∣ m)
    {μ : S} (hμ : IsPrimitiveRoot μ n) :
    finrank S (End.eigenspace ((T).baseChange S) μ) =
      Nat.card (orbits n) + finrank S (End.eigenspace ((U).baseChange S) μ) := by
  have unit : (m:S) ≠ 0 := by
    obtain ⟨k,hk⟩ := odd
    intro hm
    have dv := (CharP.cast_eq_zero_iff S 2 m).mp hm
    omega
  have card := properBinaryFirst_card_genus f
  have : Finite (Sheaf.H.{0} (constantModTwoAbelian X) 1) :=
    Nat.finite_of_card_ne_zero (card.trans_ne (by positivity))
  have : Finite (binaryOrdinaryFirst X) :=
    (binaryOrdinaryFirstUnderlying X).toEquiv.finite_iff.mpr inferInstance
  have : Module.Finite (ZMod 2) (binaryOrdinaryFirst X) := Module.Finite.of_finite
  have r := compactDeckRank_add_boundary j b pres f unit period (compactBinaryDeckEnd_pow j b pres period)
    ((hμ.pow_eq_one_iff_dvd _).mpr dvd) (hμ.ne_one hn)
  exact r.trans (congrArg (· + _) (cyclicBoundaryEigen_finrank (boundaryDeckPermutation j b pres) hμ))

/-- On the actual compact cohomology, characters of each order dividing an
odd deck period have the same multiplicity, allowing all boundary orbit lengths. -/
theorem compactFirstCyclotomicRanks (dim : topologicalKrullDim X ≤ 1) (w : b.hom ≫ f = f)
    {m n : ℕ} (hm : 1 < m) (odd : Odd m) (period : (CategoryTheory.End.of b.hom)^m = 1)
    (hn : 0 < n) (dvd : n ∣ m) {x y : S} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    finrank S (End.eigenspace ((T).baseChange S) x) =
      finrank S (End.eigenspace ((T).baseChange S) y) := by
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst n
    rw [show x = 1 by simpa using hx.pow_eq_one,show y = 1 by simpa using hy.pow_eq_one]
  rw [compactCyclotomicRank_eq_orbits_add_ordinary j f b pres odd period h dvd hx,
      compactCyclotomicRank_eq_orbits_add_ordinary j f b pres odd period h dvd hy,
      ordinaryFirstCyclotomicRanks f dim b w hm odd period hn dvd hx hy]
end DimensionGrowth.Fourier
