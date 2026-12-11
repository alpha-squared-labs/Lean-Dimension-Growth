/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightBoundaryCurveRoots
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightOpenUnitCompanion
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightTensorPowerRoots

/-! For a lisse rational representation on a smooth connected affine
curve, a unit Frobenius spectrum on a nonempty open extends to every
closed point. The bound on all tensor powers uses H¹_c on that same open. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Matrix
open Stacks.EtaleCohomology
namespace DimensionGrowth
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable (B : BigEtaleSite.{0}) {X U : B.Scheme} [IsNoetherian X.obj] [IsNoetherian U.obj]
  [IsAffine X.obj] [ConnectedSpace X.obj] [Nonempty U.obj] {k : Type} [Field k] [Fintype k]
  (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  [SmoothOfRelativeDimension 1 f] (J : CompactificationOf (Over.mk f))
  (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q) (away : 2 ≠ p)
  (ι : ℚ_[2] →+* ℂ) (j : U ⟶ X) [IsOpenImmersion (B.inclusion.map j)]
  [QuasiCompact (B.inclusion.map j ≫ f)] (x : GeometricPoint X.obj)
  {r : ℕ} (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[2]) (ct : Continuous ρ)
local notation "u" => B.inclusion.map j
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)
local notation "Z" σ:arg y:arg => (((σ) (Fr y)).val.charpoly.map ι)
local notation "UnitOnOpen" σ:arg => ∀ y : closedPoints X.obj, y.val ∈ Set.range (u).base →
    ∀ z, (Z σ y).IsRoot z → ‖z‖ = 1

include J card away ct in
private theorem curveUnitRoot_bound (units : UnitOnOpen ρ)
    (y : closedPoints X.obj) (outside : y.val ∉ Set.range (u).base) (z : ℂ) (hz : (Z ρ y).IsRoot z) :
    ‖z‖ ≤ Nat.card (X.obj.residueField y.val) := by
  let F := LAdicSheaf.representationSheaf B X x ρ ct
  have lc := LAdicSheaf.representationSheaf_isLisse B X x ρ ct
  obtain ⟨hm,hr⟩ := openUnitRepresentation_weights B f j x ρ ct ι (p^q) units
  obtain ⟨d,hd,count,lift⟩ := Deligne.boundaryCurve_roots_from_openCompact B f J p q card away ι j F lc y outside
  obtain ⟨β,root,rfl⟩ := lift z (by rwa [charpoly_rationalStalkFrobenius_representationSheaf_eq B X x f ρ ct y])
  obtain ⟨v,hv,eq⟩ := Deligne.arithmeticCompact_rootWeight B U (u ≫ f) (J.restrictOpen (u)) p q card away ι
    (LAdicSheaf.inverseImage j F) 0 (lc.inverseImage j) hm hr 1 β root
  have qge : (1 : ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.card_pos
  have le : (v : ℝ) ≤ 1 := by exact_mod_cast (show v ≤ 1 by omega)
  rw [norm_pow,eq,count,←card,Nat.cast_pow]
  apply pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _)
  exact (Real.rpow_le_rpow_of_exponent_le qge (show (v : ℝ) / 2 ≤ 1 by linarith)).trans_eq (Real.rpow_one _)

include J card away ct in
private theorem curveUnitRoot_le_one (units : UnitOnOpen ρ)
    (y : closedPoints X.obj) (outside : y.val ∉ Set.range (u).base) (z : ℂ) (hz : (Z ρ y).IsRoot z) :
    ‖z‖ ≤ 1 := by
  by_contra! lt
  obtain ⟨n,large⟩ := pow_unbounded_of_one_lt (Nat.card (X.obj.residueField y.val) : ℝ) lt
  let σ := tensorPowerRepresentation ρ n
  have us : UnitOnOpen σ := fun a ha t ht ↦ by
    simpa only [one_pow] using matrixTensorPower_root_norm ρ ι (Fr a) zero_lt_one (units a ha) n t ht
  have bound := curveUnitRoot_bound B f J p q card away ι j x σ (continuous_tensorPowerRepresentation ct n)
    us y outside _ (matrixTensorPower_root ρ ι (Fr y) hz n)
  rw [norm_pow] at bound
  exact large.not_ge bound

include J card away ct in
/-- All unit-circle Frobenius roots on a nonempty open remain on the
unit circle at the boundary, in every genus and every residue degree. -/
theorem curveUnitRoots_of_nonemptyOpen (units : UnitOnOpen ρ) :
    ∀ y z, (Z ρ y).IsRoot z → ‖z‖ = 1 := by
  intro y z hz
  by_cases inside : y.val ∈ Set.range (u).base
  · exact units y inside z hz
  apply le_antisymm (curveUnitRoot_le_one B f J p q card away ι j x ρ ct units y inside z hz)
  let σ := contragredient ρ
  have dual (a : closedPoints X.obj) : (Z σ a) = ((ρ (Fr a))⁻¹.val.charpoly.map ι) := by
    change ((contragredient ρ _).val.charpoly.map ι) = _
    rw [contragredient_val,Matrix.charpoly_transpose]
  have us : UnitOnOpen σ := fun a ha t ht ↦ by
    rw [dual] at ht
    simpa only [inv_one] using matrixInverse_root_norm ι (ρ (Fr a)) 1 (units a ha) t ht
  have invroot : (Z σ y).IsRoot z⁻¹ := by rw [dual]; exact matrixInverse_root ι (ρ (Fr y)) hz
  have le := curveUnitRoot_le_one B f J p q card away ι j x σ (continuous_contragredient ct) us y inside z⁻¹ invroot
  have pos : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro eq
    subst z
    rw [← Matrix.charpoly_map,← Matrix.mem_spectrum_iff_isRoot_charpoly] at hz
    exact spectrum.zero_notMem ℂ ((ρ (Fr y)).isUnit.map ι.mapMatrix) hz
  rw [norm_inv,inv_le_one₀ pos] at le
  exact le

end DimensionGrowth
