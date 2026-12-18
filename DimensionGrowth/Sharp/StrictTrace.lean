/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.InvariantResidualImages

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZero
public import DimensionGrowth.Sharp.StrictDifferences
import Mathlib.Tactic

/-! Exact endpoint. Adapted from InvariantRankZero. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane


theorem strict_regularRankZero (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (tiny : η ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a : Vec K n) (L : D →ₗ[K] Vec K n) (B : ℝ) (S : Set (Vec K n)),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → relMinimum D 2 ≤ A*B →
      relMinimum D 1 * relMinimum D 2 ≤ A*B^(1-6*η) →
      LinearMap.ker (dotProductEquiv K _ a) = H →
      (∀ u : D, polar F u = linForm a * linForm (L u)) →
      (∀ u : D, ∀ v ∈ D, L u ⬝ᵥ v = 0) → S ⊆ {x | x ∉ H ∧ x ∈ zeroBox F B} →
      (∀ x ∈ S, ∀ z ∈ S, ∀ hu : z-x ∈ D, z-x ∉ vertex F →
        ∃ v ∈ LinearMap.ker (dotProductEquiv K _ (L ⟨z-x,hu⟩)) ⊓ H, eval v F ≠ 0) →
      CardBound S (C*B^((n:ℝ)-2)) := by
  obtain ⟨e,pe,second⟩ := rankZero_regularHyperplane_images lattice flag K n (by omega) A η hA hη
  obtain ⟨C,pc,sum⟩ := hyperplaneImages lattice flag K n hn A η e hA hη pe tiny
  refine ⟨C,pc,?_⟩
  intro F H E D a L B S cubic big coeff inv free sub rank prod width strict ker factor radical on regular
  apply sum F H E D a L B S cubic big coeff inv free sub rank prod width strict ker factor radical on
  intro x sx z sz hu nv
  let u : D := ⟨z-x,hu⟩
  have ox := on sx
  have oz := on sz
  have count := second F H E D a (L u) x z B cubic.1 big coeff inv sub rank prod ker ox.2 oz.2 ox.1
    hu nv (factor u) (radical u) (regular x sx z sz hu nv)
  exact count.subset (Set.image_mono (fun v hv ↦ ⟨hv.2,on hv.1⟩))


theorem strict_rankZero_extremeTrace (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (tiny : η ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a : Vec K n) (L : D →ₗ[K] Vec K n) (B : ℝ),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → relMinimum D 2 ≤ A*B →
      relMinimum D 1 * relMinimum D 2 ≤ A*B^(1-6*η) →
      LinearMap.ker (dotProductEquiv K _ a) = H →
      (∀ u : D, polar F u = linForm a * linForm (L u)) →
      (∀ u : D, ∀ v ∈ D, L u ⬝ᵥ v = 0) →
      ((∀ u : D, ∀ v ∈ H, L u ⬝ᵥ v = 0) ∨
        (∀ u : D, (∀ v ∈ H, L u ⬝ᵥ v = 0) → u = 0)) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2)) := by
  classical
  obtain ⟨g,pg,good⟩ := strict_regularRankZero lattice flag K n hn A η hA hη tiny
  obtain ⟨h,ph,cut⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨_,_,actual⟩ := rankZero_actualDifference_hyperplane K n (by omega)
  refine ⟨4*h+g,by positivity,?_⟩
  intro F H E D a L B cubic big coeff inv free sub rank prod width strict ker factor radical cases
  have unit : 1 ≤ B := by linarith
  have proper := cubic_proper_on_hyperplane cubic H inv.1
  let J (u : D) := LinearMap.ker (dotProductEquiv K _ (L u))
  obtain ⟨X,countX,codim,classify⟩ : ∃ X : Set (Submodule K (Vec K n)),
      CardBound X 3 ∧ (∀ W ∈ X, finrank K W + 1 = n) ∧
      ∀ u : D, u ≠ 0 → (∀ v ∈ J u ⊓ H, eval v F = 0) → J u ∈ X := by
    rcases cases with zero | inject
    · refine ⟨∅,⟨Set.finite_empty,by simp⟩,by simp,?_⟩
      intro u _ van
      obtain ⟨x,hx,nz⟩ := proper
      exact (nz (van x ⟨zero u x hx,hx⟩)).elim
    exact rankZero_finitelyManyPolarHyperplanes hn F cubic.1 H D inv.1 proper L inject
  let S := {x | (x ∉ H ∧ x ∈ zeroBox F B) ∧ ∀ W ∈ X, x ∉ W}
  have main : CardBound S (g*B^((n:ℝ)-2)) := by
    apply good F H E D a L B S cubic big coeff inv free sub rank prod width strict ker factor radical (fun _ hx ↦ hx.1)
    intro x sx z sz hu nv
    by_contra! van
    let u : D := ⟨z-x,hu⟩
    have nu : u ≠ 0 := fun eq ↦ nv (by
      have du : z-x = 0 := congrArg Subtype.val eq
      rw [du]
      simp [vertex])
    have bad := classify u nu van
    have geometry := actual F H D a (L u) x z B cubic.1 unit ker (sub.trans inv.2.1)
      sx.1.2 sz.1.2 sx.1.1 hu nv (factor u) (radical u)
    exact sx.2 (J u) bad geometry.2.2.2.1
  let bad := {x ∈ zeroBox F B | ∃ W ∈ X, x ∈ W}
  have discarded : CardBound bad (3*(h*B^((n:ℝ)-2))) := by
    refine cardBound_of_set_cover countX bad (fun W ↦ {x ∈ zeroBox F B | x ∈ W.val}) ?_ (by positivity) ?_
    · rintro x ⟨box,W,hw,hit⟩
      exact ⟨⟨W,hw⟩,box,hit⟩
    · exact fun W ↦ cut F W B cubic (codim W W.property) unit
  have first := cut F H B cubic inv.1 unit
  have all := ((first.union discarded).union main).subset (S := zeroBox F B) (by
    intro x hx
    by_cases atH : x ∈ H
    · exact Or.inl (Or.inl ⟨hx,atH⟩)
    by_cases atX : ∃ W ∈ X, x ∈ W
    · exact Or.inl (Or.inr ⟨hx,atX⟩)
    · exact Or.inr ⟨⟨atH,hx⟩,fun W hw inside ↦ atX ⟨W,hw,inside⟩⟩)
  apply all.weaken
  exact le_of_eq (by ring)


theorem strict_rankZero_commonTrace (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (tiny : η ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D T : Submodule K (Vec K n))
      (a : Vec K n) (L : D →ₗ[K] Vec K n) (B : ℝ),
      geoForm 3 F → ¬ singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → relMinimum D 2 ≤ A*B →
      relMinimum D 1 * relMinimum D 2 ≤ A*B^(1-6*η) →
      LinearMap.ker (dotProductEquiv K _ a) = H →
      (∀ u : D, polar F u = linForm a * linForm (L u)) → (∀ u : D, ∀ v ∈ D, L u ⬝ᵥ v = 0) →
      T ≤ H → finrank K T+2 = n → (∀ u : D, ∀ x ∈ T, L u ⬝ᵥ x = 0) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2)) := by
  obtain ⟨c,pc,regular⟩ := rankZero_regularHyperplane_images lattice flag K n (by omega) A η hA hη
  obtain ⟨r,pr,residual⟩ := rankZero_residualHyperplane_images lattice flag K n (by omega) A η hA hη
  let e := max c r
  obtain ⟨g,pg,count⟩ := hyperplaneImages lattice flag K n hn A η e hA hη
    (pc.trans_le (le_max_left ..)) tiny
  obtain ⟨h,ph,cut⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨_,_,actual⟩ := rankZero_actualDifference_hyperplane K n (by omega)
  refine ⟨2*h+g,by positivity,?_⟩
  intro F H E D T a L B cubic normal big coeff inv free sub rank prod width strict ker factor radical below dim vanish
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  obtain ⟨W,dimW,test⟩ : ∃ W : Submodule K (Vec K n), finrank K W+1 = n ∧ ∀ x ∉ W,
      (∃ v ∈ T, eval v F ≠ 0) ∨ ((∀ v ∈ T, eval v F = 0) ∧ ∃ p ∈ T, eval p (polar F x) ≠ 0) := by
    by_cases proper : ∃ v ∈ T, eval v F ≠ 0
    · exact ⟨H,inv.1,fun _ _ ↦ Or.inl proper⟩
    push Not at proper
    obtain ⟨p,hp,W,hw,_,detects⟩ := normalCubic_codimTwo_tangent cubic normal T dim proper
    exact ⟨W,hw,fun x hx ↦ Or.inr ⟨proper,p,hp,fun eq ↦ hx ((detects x).mpr eq)⟩⟩
  let S := {x | (x ∉ H ∧ x ∈ zeroBox F B) ∧ x ∉ W}
  have main : CardBound S (g*B^((n:ℝ)-2)) := by
    apply count F H E D a L B S cubic big coeff inv free sub rank prod width strict ker factor radical (fun _ hx ↦ hx.1)
    intro x sx z sz hu nv
    let u : D := ⟨z-x,hu⟩
    let J := LinearMap.ker (dotProductEquiv K _ (L u))
    have geom := actual F H D a (L u) x z B cubic.1 unit ker (sub.trans inv.2.1) sx.1.2 sz.1.2 sx.1.1 hu nv
      (factor u) (radical u)
    have codim : finrank K J + 1 = n := geom.1
    have off : ¬ J ≤ H := geom.2.2.1
    have smaller : J ⊓ H < J := lt_of_le_of_ne inf_le_left (fun eq ↦ off
      (eq ▸ (show J ⊓ H ≤ H from inf_le_right)))
    have eq : J ⊓ H = T := by
      have upper : finrank K (J ⊓ H : Submodule K (Vec K n)) < finrank K J :=
        Submodule.finrank_lt_finrank_of_lt smaller
      exact (Submodule.eq_of_le_of_finrank_le (le_inf (show T ≤ J from fun v hv ↦ vanish u v hv) below)
        (by omega)).symm
    have enlarge (s : ℝ) (hs : s ≤ e) : s*planeHeight D*B^((n:ℝ)-4+η) ≤ e*planeHeight D*B^((n:ℝ)-4+η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (Height.mulHeight_pos _).le) (Real.rpow_nonneg bp.le _)
    have images : CardBound (D.mkQ '' {v | v ∈ J ∧ v ∉ H ∧ v ∈ zeroBox F B})
        (e*planeHeight D*B^((n:ℝ)-4+η)) := by
      rcases test x sx.2 with proper | ⟨on,trace⟩
      · exact (regular F H E D a (L u) x z B cubic.1 big coeff inv sub rank prod ker sx.1.2 sz.1.2 sx.1.1
          hu nv (factor u) (radical u) (eq ▸ proper)).weaken (enlarge c (le_max_left ..))
      · apply (residual F H E D a (L u) x z B cubic.1 big coeff inv sub rank prod ker sx.1.2 sz.1.2 sx.1.1
          hu nv (factor u) (radical u) (eq ▸ on) (eq ▸ trace) ?_).weaken (enlarge r (le_max_right ..))
        intro v hv
        exact ⟨L ⟨v,hv⟩,factor ⟨v,hv⟩,fun w hw ↦ vanish ⟨v,hv⟩ w (eq ▸ hw)⟩
    exact images.subset (Set.image_mono (fun v hv ↦ ⟨hv.2,hv.1.1⟩))
  have both := ((cut F H B cubic inv.1 unit).union (cut F W B cubic dimW unit)).union main
  apply (both.subset (S := zeroBox F B) ?_).weaken
  · exact le_of_eq (by ring)
  · intro x hx
    by_cases h : x ∈ H
    · exact Or.inl (Or.inl ⟨hx,h⟩)
    by_cases w : x ∈ W
    · exact Or.inl (Or.inr ⟨hx,w⟩)
    exact Or.inr ⟨⟨h,hx⟩,w⟩

/-- The complete rank-zero binary block of `Claim.twoShortDirections` over any fixed number
field. Every rank of the residual trace on H is included. -/
theorem strict_rankZero (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (tiny : η ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a : Vec K n) (L : D →ₗ[K] Vec K n) (B : ℝ),
      geoForm 3 F → ¬ singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → relMinimum D 2 ≤ A*B →
      relMinimum D 1 * relMinimum D 2 ≤ A*B^(1-6*η) →
      LinearMap.ker (dotProductEquiv K _ a) = H →
      (∀ u : D, polar F u = linForm a * linForm (L u)) → (∀ u : D, ∀ v ∈ D, L u ⬝ᵥ v = 0) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2)) := by
  obtain ⟨a,pa,extreme⟩ := strict_rankZero_extremeTrace lattice flag K n hn A η hA hη tiny
  obtain ⟨b,pb,middle⟩ := strict_rankZero_commonTrace lattice flag K n hn A η hA hη tiny
  refine ⟨max a b,pa.trans_le (le_max_left ..),?_⟩
  intro F H E D y L B cubic normal big coeff inv free sub rank prod width strict ker factors zero
  have power := Real.rpow_nonneg (show 0 ≤ B by linarith) ((n:ℝ)-2)
  rcases residualPolarTrace_trichotomy H D inv.1 rank L with edge | ⟨T,below,dim,vanish⟩
  · exact (extreme F H E D y L B cubic big coeff inv free sub rank prod width strict ker factors zero edge).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) power)
  · exact (middle F H E D T y L B cubic normal big coeff inv free sub rank prod width strict ker factors zero below dim vanish).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) power)

end DimensionGrowth.SharpPlane
