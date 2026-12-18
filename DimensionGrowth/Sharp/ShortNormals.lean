/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ShortNormalSum
public import DimensionGrowth.Sharp.ProperSurface
public import DimensionGrowth.Sharp.Transfer
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.WeakCubicPointCount
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import Mathlib.Tactic

/-! Quartic points with a short first normal. The weak cubic estimate
suffices for non-linear components on bad sections. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpCaps SharpQuartic

theorem weakSectionEstimate (K : Type) [Field K] [NumberField K] (N k : ℕ)
    (hk : 2 ≤ k) (δ : ℕ) (hd : 2 ≤ δ) (_ : δ ≤ 4) :
    varietyEstimate K N δ (· = k) (1/5) := by
  by_cases three : δ = 3
  · subst δ
    obtain ⟨C,hc,all⟩ := weakProjectiveCubic_count K (k+2) (by omega) (1/30) (by norm_num)
    rw [show ((↑(k+2:ℕ):ℝ)-2+1/6+1/30) = k+1/5 by push_cast; ring] at all
    obtain ⟨a,ha,estimate⟩ := projectiveBound_of_projection_nonneg finiteProjection conjugateIntersection
      K N k 3 (by decide) (1/5) (by norm_num) ⟨C,hc,all⟩
    exact ⟨a,ha,fun I d hi deg eq ↦ by subst d; exact estimate I hi deg⟩
  obtain ⟨M,hm,all⟩ := noncubicDimensionGrowth K N δ hd three (1/5) (by norm_num)
  exact ⟨M,hm,fun I d pr deg _ ↦ all I d pr deg⟩

def firstNormal {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Point K n) : ℝ :=
  relMinimum (coordinateAnnihilator (K ∙ x.rep)) 1

theorem normalFromMinimum {K : Type} [Field K] [NumberField K] {r : ℕ}
    (hr : 1 ≤ r) (x : Point K (r+1)) :
    ∃ U : Submodule K (Vec K (r+1)), finrank K U = r ∧ planeHeight U ≤ 2*firstNormal x ∧
      x ∈ linearPoints U := by
  let V := K ∙ x.rep
  have rank : finrank K V = 1 := finrank_span_singleton x.rep_ne_zero
  have dim := coordinateAnnihilator_rank V
  rw [rank] at dim
  obtain ⟨W,one,h,sub⟩ := firstRay hr (coordinateAnnihilator V) (Nat.add_left_cancel
    (dim.trans (Nat.add_comm r 1)))
  refine ⟨coordinateAnnihilator W,?_,by rw [coordinateAnnihilator_height]; exact h,?_⟩
  · have d := coordinateAnnihilator_rank W
    rw [one] at d
    exact Nat.add_left_cancel (d.trans (Nat.add_comm r 1))
  · apply (mem_coordinateAnnihilator W _).mpr
    intro y hy
    rw [dotProduct_comm]
    exact (mem_coordinateAnnihilator V y).mp (sub hy) _ (Submodule.mem_span_singleton_self _)

def Claim.quarticShortNormal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k : ℕ), 4 ≤ k →
    ∃ C > (0:ℝ), ∀ F : Poly K (k+3), geoForm 4 F → ∀ B ≥ (2:ℝ),
      CardBound {x ∈ atHeight (hypersurface F) B | firstNormal x ≤ B^(normalPower ↑(k+2:ℕ))}
        (C*B^(k+1))

theorem Result.quarticShortNormal : Claim.quarticShortNormal := by
  intro K _ _ k hk
  obtain ⟨C,hc,good⟩ := goodShortNormals K k hk 2 (by norm_num)
  obtain ⟨D,hd,bad⟩ := Result.sharpBadHyperplanes K (k+2) 4 (by omega) (by decide)
  obtain ⟨M,hm,piece⟩ := properSection K (k+2) k (by omega) 4 (by decide) le_rfl (1/5) (by norm_num)
    (weakSectionEstimate K (k+2) k (by omega))
  obtain ⟨A,ha,low⟩ := Result.quarticSmallDivisors K k
  refine ⟨A+C+D*2^3*M,by positivity,?_⟩
  intro F geo B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let τ := normalPower ↑(k+2:ℕ)
  obtain ⟨tp,_,small,_⟩ := normalParams (r:=↑(k+2:ℕ)) (by exact_mod_cast (show 6 ≤ k+2 by omega))
  let R := 2*B^τ
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow bo tp.le)
  let T := {U : Submodule K (Vec K (k+3)) |
    finrank K U = k+2 ∧ planeHeight U ≤ R ∧ SharpPencil.bad F 4 U}
  let X (U : T) := atHeight ((hypersurface F ∩ linearPoints U.val) ∩ offFlats k F B) B
  have parts := cardBound_of_set_cover (bad F geo R hr) (⋃ i, X i) X
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ M*B^((k:ℝ)+1/5))
    (fun i ↦ piece F geo.1 i.val i.property.1 (properHyperplane F geo (by decide) _ i.property.1) B hb)
  have paid : D*R^3*(M*B^((k:ℝ)+1/5)) ≤ D*2^3*M*B^(k+1) := by
    have le : (B^τ)^3 * B^((k:ℝ)+1/5) ≤ B^(k+1) := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp,←Real.rpow_natCast B (k+1),Nat.cast_succ]
      exact Real.rpow_le_rpow_of_exponent_le bo (by unfold τ; push_cast; push_cast at small; linarith)
    exact le_trans (le_of_eq (by dsimp only [R]; ring)) (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ D*2^3*M))
  rw [add_mul (A+C),add_mul A C]
  refine (((low F geo B bo).union (good F geo B hb)).union (parts.weaken paid)).subset ?_
  rintro x ⟨h,hx⟩
  obtain ⟨U,dim,short,mem⟩ := normalFromMinimum (r:=k+2) (by omega) x
  have cut : planeHeight U ≤ R := short.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  by_cases ok : x ∈ offFlats k F B
  · by_cases fail : SharpPencil.bad F 4 U
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨U,dim,cut,fail⟩,⟨⟨h.1,mem⟩,ok⟩,h.2⟩)
    · exact Or.inl (Or.inr ⟨h,U,dim,cut,fail,mem⟩)
  · change ¬∀ W : Submodule K (Vec K (k+3)), finrank K W = k+1 → (∀ y ∈ W, eval y F = 0) →
        planeHeight W ≤ B → x ∉ linearPoints W at ok
    push Not at ok
    obtain ⟨W,rk,van,lo,hit⟩ := ok
    exact Or.inl (Or.inl ⟨⟨W,⟨rk,van⟩,lo.trans (le_self_pow₀ bo (by decide)),hit⟩,h.2⟩)

end DimensionGrowth
