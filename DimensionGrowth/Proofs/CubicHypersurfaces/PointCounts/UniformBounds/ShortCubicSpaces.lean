/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSpaceParameters
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalRankSixPoints
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldPlaneFibres
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Set.Card.Arithmetic

/-! The short contained spaces of ambient codimension three in the short-section counts for cubic
fivefolds and sixfolds. Sum in the original Plücker height; the points outside the finite-fibre
open are counted only once by their proper intersection with the cubic. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem dyadicWidths_sum_le (m : ℕ) :
    (∑ i : Fin (m+1), (2:ℝ)^i.val) ≤ 2*2^m := by
  have geom := geom_sum_mul (2:ℝ) (m+1)
  rw [← Fin.sum_univ_eq_sum_range] at geom
  simp only [show (2:ℝ)-1 = 1 by norm_num,mul_one,pow_succ'] at geom
  linarith

/-- Uniform height summation for a quadratic bound on a family of
linear spaces. The bin contributions grow geometrically up to R. -/
theorem shortLinearSpaces_heightSum (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (S : Set (Submodule K (Vec K n))) (a : ℝ), 0 < a →
      (∀ W ∈ S, finrank K W = d+1) →
      (∀ R ≥ (1:ℝ), CardBound {W ∈ S | planeHeight W ≤ R} (a*R^2)) →
      ∀ B ≥ (1:ℝ), ∀ R ≥ (1:ℝ),
        CardBound (atHeight {p : Point K n | ∃ W ∈ S, planeHeight W ≤ R ∧ p.rep ∈ W} B)
          (c*a*(B^d*R^2+B^(d+1)*R)) := by
  classical
  obtain ⟨u,hu,linear⟩ := linearSpacePoint_height_count K n d
  refine ⟨8*u,by linarith,?_⟩
  intro S a ha rank number B hB R hR
  obtain ⟨m,lo,hi⟩ := exists_nat_pow_near hR (by norm_num : (1:ℝ) < 2)
  let H (i : Fin (m+1)) := (2:ℝ)^i.val
  let bin (i : Fin (m+1)) := {W ∈ S | H i ≤ planeHeight W ∧ planeHeight W ≤ 2*H i}
  let pts (i : Fin (m+1)) := atHeight {p : Point K n | ∃ W ∈ bin i, p.rep ∈ W} B
  let v := 4*a*u*(B^d*R+B^(d+1))
  have vpos : 0 ≤ v := by dsimp [v]; positivity
  have each (i : Fin (m+1)) : CardBound (pts i) (H i*v) := by
    have hH : 1 ≤ H i := one_le_pow₀ (by norm_num)
    have hpos := zero_lt_one.trans_le hH
    have small : H i ≤ R := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ i.isLt)).trans lo
    have indices : CardBound (bin i) (a*(2*H i)^2) := (number (2*H i) (by linarith)).subset
      (fun _ h ↦ ⟨h.1,h.2.2⟩)
    let points (W : bin i) := atHeight (linearPoints W.val) B
    have sub (W : bin i) : CardBound (points W) (u*(B^d+B^(d+1)/H i)) :=
      (linear W.val (rank _ W.property.1) B hB).weaken (mul_le_mul_of_nonneg_left
        (add_le_add_right (div_le_div_of_nonneg_left (show 0 ≤ B^(d+1) by positivity) hpos W.property.2.1) _) (zero_le_one.trans hu))
    apply (cardBound_of_set_cover indices (pts i) points ?_ (by positivity) sub).weaken
    · calc
        _ = (H i)*(4*a*u*(B^d*H i+B^(d+1))) := by field_simp; ring
        _ ≤ _ := by dsimp only [v]; gcongr
    · rintro p ⟨⟨W,hW,inW⟩,height⟩
      exact ⟨⟨W,hW⟩,inW,height⟩
  let target := atHeight {p : Point K n | ∃ W ∈ S, planeHeight W ≤ R ∧ p.rep ∈ W} B
  have covered : target ⊆ ⋃ i, pts i := by
    rintro p ⟨⟨W,hW,small,member⟩,height⟩
    have unity : 1 ≤ planeHeight W := Height.one_le_mulHeight _
    obtain ⟨j,lj,hj⟩ := exists_nat_pow_near unity (by norm_num : (1:ℝ) < 2)
    have jm : j < m+1 := by
      by_contra! ge
      exact hi.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ge).trans (lj.trans small))
    exact Set.mem_iUnion.mpr ⟨⟨j,jm⟩,⟨W,⟨hW,lj,by simpa only [H,pow_succ'] using hj.le⟩,member⟩,height⟩
  have finite := Set.finite_iUnion (fun i ↦ (each i).1)
  have mass : (∑ i, H i) ≤ 2*R := (dyadicWidths_sum_le m).trans (by gcongr)
  refine ⟨finite.subset covered,?_⟩
  calc
    (target.ncard : ℝ) ≤ ∑ i, ((pts i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard covered finite).trans (Set.ncard_iUnion_le_of_fintype pts)
    _ ≤ ∑ i, H i*v := Finset.sum_le_sum fun i _ ↦ (each i).2
    _ = (∑ i, H i)*v := (Finset.sum_mul ..).symm
    _ ≤ (2*R)*v := mul_le_mul_of_nonneg_right mass vpos
    _ = _ := by dsimp only [v]; ring

/-- A single constant for the original points on all codimension-three
rational spaces of Plücker height at most A B. -/
theorem normalCubic_shortCodimThreePoints (surfaces : Claim.cubicSurfaces)
    (K : Type) [Field K] [NumberField K] (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (d+4)), geoForm 3 F → 4 ≤ effective F →
      dimAtMost (singularCone (geometric F)) (d+1:ℕ) → ∀ B ≥ (1:ℝ),
      CardBound (atHeight (shortLinearComponentPoints F d (A*B)) B) (C*B^(d+2)) := by
  obtain ⟨D,opens⟩ := normalCubic_genericCodimThree
  obtain ⟨a,ha,count⟩ := openCubicSpaces_heightCount surfaces K d D
  obtain ⟨c,hc,sum⟩ := shortLinearSpaces_heightSum K (d+4) d
  obtain ⟨g,hg,cut⟩ := properCubicSection_height_count K (d+1) D
  refine ⟨g+c*a*(A^2+A),by positivity,?_⟩
  intro F geo eff sing B hB
  let ι := algebraMap K (Alg K)
  obtain ⟨r,G,hr,deg,hom,proper,fibres⟩ := opens (Alg K) d (geometric F) (geo.1.map _) geo.2
    ((effective_baseChange (E := Alg K) F).symm ▸ eff) sing
  let S := openCubicSpaces F G
  have onOpen := sum S a ha (fun _ h ↦ h.1) (count F G r geo.1 geo.2.ne_zero sing hom hr deg fibres)
    B hB (A*B) (one_le_mul_of_one_le_of_one_le hA hB)
  have boundary := cut (geometric F) G r (geo.1.map _) geo.2 hom hr deg proper B hB
  have budget : c*a*(B^d*(A*B)^2+B^(d+1)*(A*B)) = c*a*(A^2+A)*B^(d+2) := by ring
  apply (boundary.union (onOpen.weaken budget.le)).subset
    (show atHeight (shortLinearComponentPoints F d (A*B)) B ⊆ _ from ?_) |>.weaken (by ring_nf; rfl)
  rintro p ⟨⟨W,rk,cap,contained,inside⟩,ht⟩
  by_cases good : eval (extendVec ι p.rep) G = 0
  · exact Or.inl ⟨⟨contained _ (Submodule.subset_span ⟨_,inside,rfl⟩),good⟩,ht⟩
  · exact Or.inr ⟨⟨W,⟨rk,contained,p.rep,inside,good⟩,cap,inside⟩,ht⟩

/-- The last input for the second abnormal section in eight variables. -/
theorem abnormalRankSix_at_cutoff (surfaces : Claim.cubicSurfaces) (four : Claim.cubicFourfolds)
    (K : Type) [Field K] [NumberField K] {η : ℝ} (hη : 0 < η) : abnormalInitialEstimate K 7 2 6 η := by
  obtain ⟨a,ha,spaces⟩ := normalCubic_shortCodimThreePoints surfaces K 4 (A := 1) le_rfl
  apply abnormalRankSix_of_shortFourSpaces four K hη
  refine ⟨a,ha,?_⟩
  intro F B geo normal rank hB
  have unit : 1 ≤ B := by linarith
  obtain ⟨c,_,cod⟩ := cubic_singularCodim_exists geo
  have nc : c ≠ 1 := fun eq ↦ normal (eq ▸ cod)
  obtain ⟨v,dim,rel⟩ := cod
  have small : dimAtMost (singularCone (geometric F)) 5 := Or.inr ⟨v,dim,by omega⟩
  have h := spaces F geo (by omega) small B unit
  rw [one_mul] at h
  apply h.weaken
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by norm_num; exact hη.le)) ha.le

end DimensionGrowth
