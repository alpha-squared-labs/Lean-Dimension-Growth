/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierMovingBoundaryRanks
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierMovingBoundaryRanks
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimePunctureOrbits
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCohomologyDeckRanks
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCurveGenus

/-! The compact genus identity for a prime translation with arbitrary finite boundary. -/
public noncomputable section
open AlgebraicGeometry Stacks.Curves CategoryTheory Module
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V X : Scheme.{0}} (j : V ⟶ X) (b : X ≅ X)
    (pres : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j)
local notation "I" => {x : X // x ∉ Set.range j}

/-- The permutation induced by the automorphism of the compactification. -/
def boundaryDeckPermutation : Equiv.Perm (I) where
  toFun := boundaryDeckPoint j b pres
  invFun y := ⟨b.inv y,fun h ↦ y.prop (by
    have z := (pres (b.inv y)).mp h
    exact (Scheme.homeoOfIso b).apply_symm_apply y.val ▸ z)⟩
  left_inv x := Subtype.ext ((Scheme.homeoOfIso b).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((Scheme.homeoOfIso b).apply_symm_apply x.val)

theorem boundaryDeckPermutation_pow {p : ℕ} (period : (CategoryTheory.End.of b.hom)^p = 1) :
    (boundaryDeckPermutation j b pres)^p = 1 := by
  apply Equiv.ext
  intro x
  apply Subtype.ext
  rw [Equiv.Perm.coe_pow]
  exact (boundaryDeckPoint_iterate j b pres p x).trans (by rw [period]; rfl)

variable {K S : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field S] [Finite S] [CharP S 2]
    [IsOpenImmersion j] [Finite {x : X // x ∉ Set.range j}]
    (f : X ⟶ Spec (.of K)) [IsCurve K f] [Smooth f] [IsProper f]
    (dim : topologicalKrullDim X ≤ 1) (baseMap : b.hom ≫ f = f)
local instance punctureWeightBinaryAlgebra : Algebra (ZMod 2) S := (ZMod.castHom (by decide : 2 ∣ 2) S).toAlgebra
local notation "T" => compactBinaryDeckEnd j b pres
local notation "U" => binaryOrdinaryFirstPullback b
local notation "orbits" => MovingPunctureOrbits (boundaryDeckPermutation j b pres)

omit [Finite S] in
include f in
/-- The new term in the compact character rank counts the boundary orbits of
length p. This applies equally to a mix of ramified and unramified punctures. -/
theorem compactDeckRank_eq_moving_add_ordinary {p : ℕ} [hp : Fact p.Prime] (odd : Odd p)
    (order : (CategoryTheory.End.of b.hom)^p = 1) (compactOrder : (T)^p = 1)
    {ζ : S} (prim : IsPrimitiveRoot ζ p) :
    finrank S (End.eigenspace ((T).baseChange S) ζ) = Nat.card (orbits) +
      finrank S (End.eigenspace ((U).baseChange S) ζ) := by
  have nz : (p:S) ≠ 0 := by
    obtain ⟨n,e⟩ := odd
    intro z
    have dv := (CharP.cast_eq_zero_iff S 2 p).mp z
    omega
  have card := properBinaryFirst_card_genus f
  have : Finite (Sheaf.H.{0} (constantModTwoAbelian X) 1) := Nat.finite_of_card_ne_zero (card.trans_ne (by positivity))
  have : Finite (binaryOrdinaryFirst X) := (binaryOrdinaryFirstUnderlying X).toEquiv.finite_iff.mpr inferInstance
  have : Module.Finite (ZMod 2) (binaryOrdinaryFirst X) := Module.Finite.of_finite
  have eq := compactDeckRank_add_boundary j b pres f nz order compactOrder prim.pow_eq_one (prim.ne_one hp.out.one_lt)
  have rank := primeBoundaryEigen_finrank (boundaryDeckPermutation j b pres)
    (boundaryDeckPermutation_pow j b pres order) prim.pow_eq_one (prim.ne_one hp.out.one_lt)
  exact eq.trans (congrArg (· + _) rank)

include dim baseMap in
/-- The Jacobian genus relation expressed with the original compact
primitive weight and the moving boundary cycles. -/
theorem compactDeckGenus_withOrbits {p : ℕ} [Fact p.Prime] (odd : Odd p)
    (order : (CategoryTheory.End.of b.hom)^p = 1) (compactOrder : (T)^p = 1)
    {ζ : S} (prim : IsPrimitiveRoot ζ p) :
    2 * genus f + (p-1) * Nat.card (orbits) =
      finrank S (End.eigenspace ((U).baseChange S) 1) + (p-1)*finrank S (End.eigenspace ((T).baseChange S) ζ) := by
  rw [ordinaryFirstDeckRanks f dim b baseMap odd order prim,
      compactDeckRank_eq_moving_add_ordinary j b pres f odd order compactOrder prim,Nat.mul_add]
  omega
end DimensionGrowth.Fourier
