/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicDegreeDropCount
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.OrdinaryCurveBoxProjection

/-! The one-boundary branch for a space cubic in the strong coefficient-height cutoff. Retaining eight ninths
of each rational root's logarithmic height suffices for the required
1/11 exponent even with the coarse P^(1/2) archimedean frame bound. -/

public noncomputable section
open Filter NumberField MvPolynomial
namespace DimensionGrowth

private theorem positiveReductionDegree {K k : Type} [Field K] [NumberField K] [Field k]
    (red : 𝓞 K →+* k) (g : Poly (𝓞 K) 2) (prim : map red g ≠ 0) (T : ℝ)
    (point : (zeroBox (map (algebraMap (𝓞 K) K) g) T).Nonempty) : 1 ≤ (map red g).totalDegree := by
  obtain ⟨z,hz⟩ := point
  let x (i : Fin 2) : 𝓞 K := ⟨z i,hz.1.1 i⟩
  let φ := algebraMap (𝓞 K) K
  have zero : eval x g = 0 := RingOfIntegers.coe_injective (by
    change φ (eval x g) = φ 0
    rw [map_eval,map_zero]
    exact hz.2)
  by_contra! low
  have h := totalDegree_eq_zero_iff_eq_C.mp (show (map red g).totalDegree = 0 by omega)
  have value := (map_eval red x g).symm.trans ((congrArg red zero).trans red.map_zero)
  rw [h,eval_C] at value
  exact prim (by rw [h,value,map_zero])

theorem singleBoundaryCubic_planeCount (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (𝓞 K) 2) (T : ℝ), 1 ≤ T → T ≤ B^A → g.totalDegree = 3 →
      Irreducible (geometric (map (algebraMap (𝓞 K) K) g)) →
      ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red → 5 < ringChar k →
      let P : ℝ := (RingHom.ker red).absNorm
      let p := planeBoundaryPolynomial g
      P ≤ B^A → map red g ≠ 0 →
      ((map red g).totalDegree < 3 ∨ p.natDegree = 3 ∧ projectedBoundaryChart p (RingHom.ker red) ∧ p.Splits ∧
        ∀ x : K, p.IsRoot x → P^(4/9:ℝ) ≤ A*Height.mulHeight₁ x) →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) g) T)
        (C*B^η*max 1 (T^(1/3:ℝ)*P^(-4/27:ℝ))) := by
  obtain ⟨D,hD,height⟩ := projectedBoundary_weightedHeight K A hA
  refine ⟨32*D,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),cubicDegreeDrop_pointCount other gain K A η hA hη,
    varyingPlaneCurve_unprescribed other K (e := 3) (by decide) (by decide) A η hA hη] with B one drop full
  intro g T hT wt dg irr k _ _ red sur ch P p pc prim alt
  let prime := RingHom.ker red
  let : prime.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  have pn : 1 ≤ P := by
    change (1:ℝ) ≤ (prime.absNorm:ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (NeZero.ne prime)))
  have pp := zero_lt_one.trans_le pn
  have dp := zero_lt_one.trans_le hD
  let S := zeroBox (map (algebraMap (𝓞 K) K) g) T
  rcases S.eq_empty_or_nonempty with empty | ne
  · change CardBound S _; rw [empty]; exact ⟨Set.finite_empty,by simp; positivity⟩
  rcases alt with lower | ⟨degree,chart,split,roots⟩
  · have count := drop g T hT wt dg irr k red sur ch prim (positiveReductionDegree red g prim T ne) (by omega) pc
    apply count.weaken
    have factor : P^(-1/6:ℝ) ≤ P^(-4/27:ℝ) := Real.rpow_le_rpow_of_exponent_le pn (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (zero_le_one.trans one) _))
      (max_le_max_left _ (mul_le_mul_of_nonneg_left factor (Real.rpow_nonneg (zero_le_one.trans hT) _)))
      ((by norm_num : 0 ≤ (1:ℝ)).trans (le_max_left ..)) (by positivity)
  · have h := height g T (by omega) (by omega) (degree.trans dg.symm) prime (NeZero.ne prime) chart (4/9) roots
    have card : p.roots.card = 3 := split.natDegree_eq_card_roots.symm.trans degree
    let M := weightedCoefficientHeight g T
    have exp : ((g.totalDegree:ℝ)-p.roots.card)/4+4/9*(p.roots.card:ℝ) = 4/3 := by rw [dg,card]; norm_num
    change P^(((g.totalDegree:ℝ)-p.roots.card)/4+4/9*(p.roots.card:ℝ)) ≤ D*M at h
    rw [exp] at h
    have hm : P^(4/3:ℝ)/D ≤ M := (div_le_iff₀ dp).mpr (by simpa only [mul_comm M D] using h)
    have save : M^(-1/9:ℝ) ≤ D*P^(-4/27:ℝ) := calc
      _ ≤ (P^(4/3:ℝ)/D)^(-1/9:ℝ) := Real.rpow_le_rpow_of_nonpos (div_pos (Real.rpow_pos_of_pos pp _) dp) hm (by norm_num)
      _ = D^(1/9:ℝ)*P^(-4/27:ℝ) := by
        rw [Real.div_rpow (Real.rpow_nonneg pp.le _) dp.le,div_eq_mul_inv,← Real.rpow_neg dp.le,← Real.rpow_mul pp.le,mul_comm]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le hD (by norm_num : (1/9:ℝ) ≤ 1)) (Real.rpow_nonneg pp.le _)
    have count := full g T hT wt dg irr
    norm_num only [Nat.cast_ofNat,show (3:ℝ)^2=9 by norm_num] at count
    rw [show -(1/9:ℝ) = -1/9 by ring] at count
    apply count.weaken
    have mx : max 1 (T^(1/3:ℝ)*M^(-1/9:ℝ)) ≤ D*max 1 (T^(1/3:ℝ)*P^(-4/27:ℝ)) := by
      apply max_le (one_le_mul_of_one_le_of_one_le hD (le_max_left ..))
      calc
        _ ≤ T^(1/3:ℝ)*(D*P^(-4/27:ℝ)) := mul_le_mul_of_nonneg_left save (Real.rpow_nonneg (zero_le_one.trans hT) _)
        _ = D*(T^(1/3:ℝ)*P^(-4/27:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) dp.le
    calc
      _ ≤ 32*B^η*(D*max 1 (T^(1/3:ℝ)*P^(-4/27:ℝ))) := mul_le_mul_of_nonneg_left mx (by positivity)
      _ = _ := by ring

theorem singleBoundaryCubic_scales {B T P L ζ : ℝ} (one : 1 ≤ B) (scale : 1 ≤ L)
    (loss : 0 ≤ ζ) (width : 0 ≤ T) (cap : T ≤ L*B^(5/11+ζ)) (norm : B^(9/22:ℝ) ≤ P) :
    max 1 (T^(1/3:ℝ)*P^(-4/27:ℝ)) ≤ L*B^(1/11+ζ/3) := by
  have bp := zero_lt_one.trans_le one
  have lp := zero_lt_one.trans_le scale
  apply max_le (one_le_mul_of_one_le_of_one_le scale (Real.one_le_rpow one (by linarith)))
  calc
    _ ≤ (L*B^(5/11+ζ))^(1/3:ℝ)*(B^(9/22:ℝ))^(-4/27:ℝ) := mul_le_mul
      (Real.rpow_le_rpow width cap (by norm_num))
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos bp _) norm (by norm_num))
      (Real.rpow_nonneg ((Real.rpow_nonneg bp.le _).trans norm) _) (by positivity)
    _ = L^(1/3:ℝ)*B^(1/11+ζ/3) := by
      rw [Real.mul_rpow lp.le (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le,← Real.rpow_mul bp.le,
        mul_assoc,← Real.rpow_add bp]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le scale (by norm_num : (1/3:ℝ) ≤ 1)) (Real.rpow_nonneg bp.le _)
end DimensionGrowth
