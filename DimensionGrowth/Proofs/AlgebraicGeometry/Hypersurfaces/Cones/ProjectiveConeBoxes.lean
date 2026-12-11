/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators

/-! From a projective height estimate to a count of all integral vectors
on its homogeneous cone, including the endpoint exponent one in the short vertex quotient bound. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A projective direction of height H contributes O_K(1+B/H) vectors.
The constant is common to all point sets and affine representatives
obeying the specified projective estimate. -/
theorem integralVectors_of_projectiveDirections (K : Type) [Field K] [NumberField K] (n : ℕ)
    (u A τ : ℝ) (hu : 1 ≤ u) (hA : 0 < A) (hτ : 0 < τ) :
    ∃ C > (0 : ℝ), ∀ (S : Set (Point K n)) (T : Set (Vec K n)),
      (∀ x∈T, ∀ h : x≠0, Projectivization.mk K x h ∈ S) →
      (∀ R : ℝ, 2 ≤ R → CardBound (atHeight S R) (A * R^(u+τ))) →
      ∀ B : ℝ, 1 ≤ B → CardBound {x∈integralBox K n B | x∈T} (C * B^(u+2*τ)) := by
  classical
  obtain ⟨c, hc, lines⟩ := subspaceBox_height_count K n
  let v := u + τ
  let D := A * (2:ℝ)^v * (2*c)
  let L := 1/(τ*Real.log 2) + 1
  have cp := zero_lt_one.trans_le hc
  have dp : 0 < D := by dsimp [D]; positivity
  have lp : 0 < L := by dsimp [L]; positivity
  refine ⟨1 + L*D, by positivity, ?_⟩
  intro S T direction proj B hB
  have bp := zero_lt_one.trans_le hB
  obtain ⟨m, low, high⟩ := exists_nat_pow_near hB (by norm_num : (1:ℝ) < 2)
  let R (i : Fin (m+1)) := (2:ℝ)^i.val
  let bin (i : Fin (m+1)) := {p ∈ S | R i ≤ p.mulHeight ∧ p.mulHeight ≤ 2*R i}
  let line (p : Point K n) := translateSet (K ∙ p.rep) 0 ∩ integralBox K n B
  let pts (i : Fin (m+1)) := ⋃ p : bin i, line p.val
  have each (i : Fin (m+1)) : CardBound (pts i) (D*B^v) := by
    let t := R i
    have unit : 1 ≤ t := one_le_pow₀ (by norm_num)
    have tp := zero_lt_one.trans_le unit
    have tb : t ≤ B := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ i.isLt)).trans low
    have cap := (proj (2*t) (by linarith)).subset (S := bin i) (fun _ h ↦ ⟨h.1,h.2.2⟩)
    have per (p : bin i) : CardBound (line p.val) (2*c*(B/t)) := by
      have count := lines (K ∙ p.val.rep) 0 (finrank_span_singleton p.val.rep_ne_zero) 0 B hB
      rw [planeHeight_pointSpan, Nat.zero_add, pow_zero, pow_one] at count
      have q := div_le_div_of_nonneg_left bp.le tp p.property.2.1
      exact count.weaken ((mul_le_mul_of_nonneg_left
        (add_le_add ((one_le_div tp).mpr tb) q) cp.le).trans_eq (by ring))
    have cover := cardBound_of_set_cover cap (pts i) (fun p ↦ line p.val)
      (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ 2*c*(B/t)) per
    have power := Real.rpow_le_rpow tp.le tb (show 0 ≤ v-1 by dsimp [v]; linarith)
    refine cover.weaken ?_
    calc
      A*(2*t)^v*(2*c*(B/t)) = D * (t^(v-1)*B) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) tp.le, Real.rpow_sub_one tp.ne']
        dsimp only [D]
        ring
      _ ≤ D*(B^(v-1)*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right power bp.le) dp.le
      _ = _ := by rw [Real.rpow_sub_one bp.ne', div_mul_cancel₀ _ bp.ne']
  have allBins := cardBound_of_finite_cover (⋃ i, pts i) pts (fun _ h ↦ Set.mem_iUnion.mp h) each
  have aggregate : CardBound (⋃ i, pts i) (L*D*B^(u+2*τ)) := by
    apply allBins.weaken
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (L*B^τ)*(D*B^v) := mul_le_mul_of_nonneg_right (dyadicLevels_bound hB hτ low)
        (mul_nonneg dp.le (Real.rpow_nonneg bp.le _))
      _ = _ := by rw [show u+2*τ = τ+v by dsimp [v]; ring, Real.rpow_add bp τ v]; ring
  have origin : CardBound ({0} : Set (Vec K n)) 1 := ⟨Set.finite_singleton _, by simp⟩
  have sub : {x∈integralBox K n B | x∈T} ⊆ {0} ∪ ⋃ i, pts i := by
    rintro x ⟨box, van⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    let p := Projectivization.mk K x hx
    obtain ⟨a, rep⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
    change (a:K) • x = p.rep at rep
    have on : p ∈ S := direction x van hx
    have small : p.mulHeight ≤ B := by
      rw [Projectivization.mulHeight_mk]
      exact height_of_integralWidth x hB (fun i ↦ ⟨box.1 i,box.2 i⟩)
    obtain ⟨j, lj, hj⟩ := exists_nat_pow_near (Projectivization.one_le_mulHeight p) (by norm_num : (1:ℝ) < 2)
    have jm : j < m+1 := by
      by_contra! ge
      exact high.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ge).trans (lj.trans small))
    have inside : p ∈ bin ⟨j,jm⟩ := ⟨on,lj,by simpa only [R, pow_succ'] using hj.le⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨j,jm⟩, Set.mem_iUnion.mpr ⟨⟨p,inside⟩, ?_, box⟩⟩)
    change x - 0 ∈ K ∙ p.rep
    rw [sub_zero]
    exact Submodule.mem_span_singleton.mpr ⟨(a:K)⁻¹, by rw [← rep, inv_smul_smul₀ a.ne_zero]⟩
  refine ((origin.union aggregate).subset sub).weaken ?_
  rw [add_mul (1:ℝ) (L*D),one_mul]
  exact add_le_add (Real.one_le_rpow hB (show 0 ≤ u+2*τ by linarith)) le_rfl

/-- The homogeneous hypersurface version used in the short-vertex quotient. -/
theorem coneBox_of_projectiveCount (K : Type) [Field K] [NumberField K] (n : ℕ)
    (u A τ : ℝ) (hu : 1 ≤ u) (hA : 0 < A) (hτ : 0 < τ) :
    ∃ C > (0 : ℝ), ∀ (F : Poly K n) (d : ℕ), F.IsHomogeneous d →
      (∀ R : ℝ, 2 ≤ R → CardBound (atHeight (hypersurface F) R) (A * R^(u+τ))) →
      ∀ B : ℝ, 1 ≤ B → CardBound (zeroBox F B) (C * B^(u+2*τ)) := by
  obtain ⟨C, pos, count⟩ := integralVectors_of_projectiveDirections K n u A τ hu hA hτ
  refine ⟨C,pos,?_⟩
  intro F d hom proj
  apply count (hypersurface F) {x | eval x F=0} _ proj
  intro x hx nz
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K x nz
  change (a:K) • x = (Projectivization.mk K x nz).rep at rep
  change eval (Projectivization.mk K x nz).rep F=0
  rw [←rep,hom.eval_smul,show eval x F=0 from hx,mul_zero]

end DimensionGrowth
