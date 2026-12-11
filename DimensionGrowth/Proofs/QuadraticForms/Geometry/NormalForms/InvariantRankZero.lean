/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.InvariantResidualImages

/-! The original integral box in the full rank-zero binary block,
including the case of a pencil with a common codimension-two trace. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- A two-dimensional family of residual polar normals restricts on H
either to zero, injectively, or to a line of forms with a common
kernel of codimension two in the ambient space. -/
theorem residualPolarTrace_trichotomy {k : Type} [Field k] {n : ℕ}
    (H D : Submodule k (Vec k n)) (hyper : finrank k H+1 = n) (rank : finrank k D = 2)
    (L : D →ₗ[k] Vec k n) :
    ((∀ u : D, ∀ x ∈ H, L u ⬝ᵥ x = 0) ∨ (∀ u : D, (∀ x ∈ H, L u ⬝ᵥ x = 0) → u = 0)) ∨
      ∃ T : Submodule k (Vec k n), T ≤ H ∧ finrank k T+2 = n ∧ ∀ u : D, ∀ x ∈ T, L u ⬝ᵥ x = 0 := by
  let f := H.dualRestrict.comp ((dotProductEquiv k _).toLinearMap.comp L)
  by_cases zero : f = 0
  · exact Or.inl (Or.inl (fun u x hx ↦ show (f u) ⟨x,hx⟩ = 0 from by rw [zero]; rfl))
  by_cases inj : Function.Injective f
  · exact Or.inl (Or.inr (fun u vanish ↦ inj ((LinearMap.ext (fun x ↦ vanish x x.property) :
      f u = 0).trans f.map_zero.symm)))
  have nk : finrank k f.ker ≠ 0 := fun h ↦ inj (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have nr : finrank k f.range ≠ 0 := fun h ↦ zero (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  have dimensions := f.finrank_range_add_finrank_ker
  have line : finrank k f.range = 1 := by omega
  obtain ⟨v,nv⟩ : ∃ v : D, f v ≠ 0 := by
    by_contra! every
    exact zero (LinearMap.ext every)
  let T := (f v).ker.map H.subtype
  have ht : finrank k T = finrank k (f v).ker :=
    (Submodule.equivMapOfInjective H.subtype H.subtype_injective (f v).ker).finrank_eq.symm
  have hv := (f v).finrank_ker_add_one_of_ne_zero nv
  refine Or.inr ⟨T,?_,by omega,?_⟩
  · rintro x ⟨y,_,rfl⟩
    exact y.property
  · rintro u x ⟨y,hy,rfl⟩
    have nvr : f.rangeRestrict v ≠ 0 := fun h ↦ nv (congrArg Subtype.val h)
    obtain ⟨t,eq⟩ := exists_smul_eq_of_finrank_eq_one line nvr (f.rangeRestrict u)
    have eq' : t • f v = f u := congrArg Subtype.val eq
    change f u y = 0
    rw [← eq',LinearMap.smul_apply,show f v y = 0 from hy,smul_zero]

/-- A common codimension-two trace T is the entire intersection of H
with each second hyperplane from an actual nonvertex difference. If
the cubic vanishes on T, a single tangent hyperplane collects all
points at which the residual trace could vanish. -/
theorem twoShortDirections_rankZero_commonTrace (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D T : Submodule K (Vec K n))
      (a : Vec K n) (L : D →ₗ[K] Vec K n) (B : ℝ),
      geoForm 3 F → ¬ singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → relMinimum D 2 ≤ A*B →
      LinearMap.ker (dotProductEquiv K _ a) = H →
      (∀ u : D, polar F u = linForm a * linForm (L u)) → (∀ u : D, ∀ v ∈ D, L u ⬝ᵥ v = 0) →
      T ≤ H → finrank K T+2 = n → (∀ u : D, ∀ x ∈ T, L u ⬝ᵥ x = 0) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨c,pc,regular⟩ := rankZero_regularHyperplane_images lattice flag K n (by omega) A η hA hη
  obtain ⟨r,pr,residual⟩ := rankZero_residualHyperplane_images lattice flag K n (by omega) A η hA hη
  let e := max c r
  obtain ⟨g,pg,count⟩ := twoShortDirections_rankZero_of_hyperplaneImages lattice flag K n hn A η e hA hη
    (pc.trans_le (le_max_left ..))
  obtain ⟨h,ph,cut⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨_,_,actual⟩ := rankZero_actualDifference_hyperplane K n (by omega)
  refine ⟨2*h+g,by positivity,?_⟩
  intro F H E D T a L B cubic normal big coeff inv free sub rank prod width ker factor radical below dim vanish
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
  have main : CardBound S (g*B^((n:ℝ)-2+η)) := by
    apply count F H E D a L B S cubic big coeff inv free sub rank prod width ker factor radical (fun _ hx ↦ hx.1)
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
  · have powers := Real.rpow_le_rpow_of_exponent_le unit (show (n:ℝ)-2 ≤ n-2+η by linarith)
    calc
      _ = (2*h)*B^((n:ℝ)-2)+g*B^((n:ℝ)-2+η) := by ring
      _ ≤ (2*h)*B^((n:ℝ)-2+η)+g*B^((n:ℝ)-2+η) := by gcongr
      _ = _ := (add_mul ..).symm
  · intro x hx
    by_cases h : x ∈ H
    · exact Or.inl (Or.inl ⟨hx,h⟩)
    by_cases w : x ∈ W
    · exact Or.inl (Or.inr ⟨hx,w⟩)
    exact Or.inr ⟨⟨h,hx⟩,w⟩

/-- The complete rank-zero binary block of `Claim.twoShortDirections` over any fixed number
field. Every rank of the residual trace on H is included. -/
theorem twoShortDirections_rankZero (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n))
      (a : Vec K n) (L : D →ₗ[K] Vec K n) (B : ℝ),
      geoForm 3 F → ¬ singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → relMinimum D 2 ≤ A*B →
      LinearMap.ker (dotProductEquiv K _ a) = H →
      (∀ u : D, polar F u = linForm a * linForm (L u)) → (∀ u : D, ∀ v ∈ D, L u ⬝ᵥ v = 0) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨a,pa,extreme⟩ := twoShortDirections_rankZero_extremeTrace lattice flag K n hn A η hA hη
  obtain ⟨b,pb,middle⟩ := twoShortDirections_rankZero_commonTrace lattice flag K n hn A η hA hη
  refine ⟨max a b,pa.trans_le (le_max_left ..),?_⟩
  intro F H E D y L B cubic normal big coeff inv free sub rank prod width ker factors zero
  have power := Real.rpow_nonneg (show 0 ≤ B by linarith) ((n:ℝ)-2+η)
  rcases residualPolarTrace_trichotomy H D inv.1 rank L with edge | ⟨T,below,dim,vanish⟩
  · exact (extreme F H E D y L B cubic big coeff inv free sub rank prod width ker factors zero edge).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) power)
  · exact (middle F H E D T y L B cubic normal big coeff inv free sub rank prod width ker factors zero below dim vanish).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) power)

end DimensionGrowth
