/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularDirectImageRanks

/-! Cyclotomic ranks of the regular covering for characters with equal kernels. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped IntermediateField TensorProduct
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier
open Stacks.AlgebraicGeometry.ProjPolyChart
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
variable (S : Type) [Field S] [Finite S] [CharP S 2]
local notation "G" => Gal(C.N/RatFunc (Alg k))
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "V" => (finiteEtaleToEtale (U)).obj B.cover
local notation "Hc" => fourierCompactModuleFunctor D.u S 1

/-- Characters with the same kernel give values of equal order at each
element, independently of cyclicity of the subgroup. -/
theorem characterOrder_eq_of_sameKernel {H S : Type*} [Group H] [Field S]
    (α β : H →* Sˣ) (same : α.ker = β.ker) (h : H) :
    orderOf (α h) = orderOf (β h) := by
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  rw [← map_pow, ← map_pow]
  change h ^ n ∈ α.ker ↔ h ^ n ∈ β.ker
  rw [same]

namespace SubgroupPermutationCover
local notation "a₀" g:arg => regularOpenDeck D C B g

local notation "deck" g:arg => schemeConstantDeck (V) S (a₀ g) (regularOpenDeck_over D C B g)
local notation "directOp" g:arg => ((Hc).map (deck g)).hom

/-- On the original common covering, at every element of any odd-order
subgroup the two deck weight spaces associated with same-kernel characters
have equal compact first cohomology ranks. -/
theorem regularDirectImageSameKernelRanks [NeZero (2 : Alg k)]
    (H : Subgroup (G)) (hc : ¬ 2 ∣ Nat.card H) (h : H)
    (α β : H →* Sˣ) (same : α.ker = β.ker) :
    finrank S (Module.End.eigenspace (directOp (h : G)) (α h : S)) =
      finrank S (Module.End.eigenspace (directOp (h : G)) (β h : S)) := by
  classical
  by_cases one : h = 1
  · have eq : (α h : S) = (β h : S) := congrArg Units.val ((congrArg α one).trans (α.map_one.trans (β.map_one.symm.trans (congrArg β one).symm)))
    rw [eq]
  have sub : orderOf (h : G) = orderOf h := orderOf_injective H.subtype H.subtype_injective h
  have dvdH := orderOf_dvd_natCard h
  have nd : ¬ 2 ∣ orderOf h := fun dv ↦ hc (dv.trans dvdH)
  have odd : Odd (orderOf h) := Nat.not_even_iff_odd.mp (fun e ↦ nd e.two_dvd)
  have pos : 0 < orderOf h := orderOf_pos h
  have gt : 1 < orderOf h := lt_of_le_of_ne pos (Ne.symm (fun e ↦ one (orderOf_eq_one_iff.mp e)))
  have prim (χ : H →* Sˣ) : IsPrimitiveRoot (χ h : S) (orderOf (χ h)) := by
    rw [← orderOf_units (y := χ h)]
    exact IsPrimitiveRoot.orderOf _
  have eq := characterOrder_eq_of_sameKernel α β same h
  apply regularDirectImageCyclotomicRanks D C B S (h : G) (sub ▸ gt) (sub ▸ odd) (orderOf_pos (α h))
  · rw [sub]
    exact orderOf_dvd_of_pow_eq_one (by rw [←map_pow,pow_orderOf_eq_one,map_one])
  · exact prim α
  · exact eq ▸ prim β

end SubgroupPermutationCover
end DimensionGrowth.Fourier
