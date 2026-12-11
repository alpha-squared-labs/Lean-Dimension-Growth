/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverChartHeight
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverShear
import DimensionGrowth.Proofs.Arithmetic.Divisibility.MinorProductUpper

/-! The global upper bound in the homogeneous determinant comparison.
A bounded chart shear detects the projective coefficient height and
preserves the original maximal-minor ideal over the ring of integers. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical BigOperators
namespace DimensionGrowth

/-- For the original projective rows, log norm of the maximal-minor ideal
is at most tm log T − s log H(F) + O_K,n,δ,A(tm+s), uniformly in F, T and t.
Here s and m are the two exact Hilbert ranks. -/
theorem projectiveCover_minorUpper (K : Type) [Field K] [NumberField K] (n δ : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ L ≥ (0:ℝ), ∀ {t : ℕ} (Q : Poly (𝓞 K) (n+1)) (T : ℝ),
      Q.IsHomogeneous δ → Q ≠ 0 → 1 ≤ δ → δ ≤ t → 1 ≤ T →
      let F := MvPolynomial.map (algebraMap (𝓞 K) K) Q
      let s := (t-δ+n).choose n
      let m := (t+n).choose n-s
      ∀ rows : ProjectiveCoverFrame F T A m,
        let I := rowMinorIdeal (projectiveChartEvaluation rows.x t)
        I ≠ ⊥ → Real.log I.absNorm ≤ ((t:ℝ)*m)*Real.log T - s*Real.log (coeffHeight F) +
          L*((t:ℝ)*m+s) := by
  obtain ⟨H,C,hH,hC,centre⟩ := projectiveCover_chartCentre K n δ
  let k := finrank ℚ K
  let M := (2:ℝ)^k*(A*H)
  have two : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have unit : 1 ≤ M := one_le_mul_of_one_le_of_one_le two (one_le_mul_of_one_le_of_one_le hA hH)
  let D := (k:ℝ)*(((n:ℝ)+1)*Real.log 2) + Real.log M
  let L := D + Real.log C
  have dpos : 0 ≤ D := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (by positivity) (Real.log_nonneg (by norm_num)))) (Real.log_nonneg unit)
  refine ⟨L,add_nonneg dpos (Real.log_nonneg hC),?_⟩
  intro t Q T hom nonzero hδ ht one F s m rows I nz
  let h := t-δ
  let φ := algebraMap (𝓞 K) K
  let g := integralFirstChart Q
  have add : h+δ=t := Nat.sub_add_cancel ht
  have dim : m+Fintype.card (AffineTerms n h) = Fintype.card (AffineTerms n (h+δ)) := by
    rw [card_affineTerms,card_affineTerms,add]
    exact Nat.sub_add_cancel (Nat.choose_le_choose n (Nat.add_le_add_right (Nat.sub_le t δ) n))
  have chart : MvPolynomial.map φ g = firstChart 1 F := integralFirstChart_map φ Q
  have deg : g.totalDegree ≤ δ := by
    have bound := (homogenized_firstChart (hom.map φ)).1
    rw [← chart] at bound
    have supp : (MvPolynomial.map φ g).support = g.support := support_map_of_injective g RingOfIntegers.coe_injective
    simpa only [totalDegree,supp] using bound
  obtain ⟨y,small,ny,height⟩ := centre Q hom nonzero
  have on (i) : eval (firstChartCoordinates (φ ∘ rows.x i)) (MvPolynomial.map φ g) = 0 :=
    chart ▸ rows.on_chart i (hom.map φ)
  have estimate := projectiveChart_centreNormBound dim g deg rows.x rows.first_ne_zero on (add ▸ nz)
    y ny (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans one)) hH rows.width small
  dsimp only at estimate
  rw [card_affineTerms,add,show (2:ℝ)^finrank ℚ K*(A*T*H) = M*T by dsimp [M,k]; ring] at estimate
  let J := affineCoefficientIdeal g
  let Y := Ideal.span {eval y g}
  have jp : 0 < (J.absNorm:ℝ) := by
    have ng : g ≠ 0 := fun z ↦ ny (by rw [show integralFirstChart Q=g from rfl,z,map_zero])
    obtain ⟨d,hd⟩ := support_nonempty.mpr ng
    have nj : J ≠ ⊥ := by
      intro bot
      have mem : g.coeff d ∈ J := Ideal.subset_span (Set.mem_range_self d)
      rw [bot,Submodule.mem_bot] at mem
      exact (mem_support_iff.mp hd) mem
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nj)
  have yp : 0 < (Y.absNorm:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ny))
  have ip : 0 < (I.absNorm:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nz)
  have fp : 0 < (m.factorial:ℝ) := by exact_mod_cast m.factorial_pos
  have hp : 0 < coeffHeight F := Height.mulHeight_pos _
  have mp := zero_lt_one.trans_le unit
  have tp := zero_lt_one.trans_le one
  change (Y.absNorm:ℝ)^s * I.absNorm ≤ (m.factorial:ℝ)^k*(M*T)^(t*m)*(J.absNorm:ℝ)^s at estimate
  change coeffHeight F*(J.absNorm:ℝ) ≤ C*Y.absNorm at height
  have det := Real.log_le_log (mul_pos (pow_pos yp s) ip) estimate
  have htC := Real.log_le_log (mul_pos hp jp) height
  rw [Real.log_mul (pow_pos yp s).ne' ip.ne',Real.log_mul (by positivity) (pow_pos jp s).ne',
    Real.log_mul (pow_pos fp k).ne' (pow_pos (mul_pos mp tp) _).ne',Real.log_pow,Real.log_pow,
    Real.log_pow,Real.log_pow,Real.log_mul mp.ne' tp.ne',Nat.cast_mul] at det
  rw [Real.log_mul hp.ne' jp.ne',Real.log_mul (zero_lt_one.trans_le hC).ne' yp.ne'] at htC
  have fac := mul_le_mul_of_nonneg_left (evaluationMinor_logFactorial (hδ.trans ht)
    (show m ≤ (t+n).choose n from Nat.sub_le ..)) (Nat.cast_nonneg k (α := ℝ))
  have coef := mul_le_mul_of_nonneg_left htC (Nat.cast_nonneg s (α := ℝ))
  have combined : Real.log I.absNorm ≤ ((t:ℝ)*m)*Real.log T - s*Real.log (coeffHeight F) +
      D*((t:ℝ)*m) + Real.log C*s := by
    dsimp only [D]
    linarith only [det,fac,coef]
  have e1 := mul_nonneg dpos (Nat.cast_nonneg s (α := ℝ))
  have e2 := mul_nonneg (Real.log_nonneg hC) (show 0 ≤ (t:ℝ)*m by positivity)
  dsimp only [L]
  linarith only [combined,e1,e2]

/-- For a specified uniform archimedean constant L it suffices to beat
the global upper bound at one degree with the original PS degree cost. -/
def projectiveMinorLowerComparison : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e δ : ℕ), 1 ≤ e → 2 ≤ δ →
    ∀ E ≥ (1:ℝ), ∀ D ≥ (1:ℝ), ∀ A ≥ (1:ℝ), ∀ L ≥ (0:ℝ), ∃ C : ℝ,
    ∀ (Q : Poly (𝓞 K) (e+2)) (T : ℝ), let F := MvPolynomial.map (algebraMap (𝓞 K) K) Q
      Q.IsHomogeneous δ → Irreducible (geometric F) → 2 ≤ T → largeCoefficients F (T^E) →
      ((affineCoefficientIdeal Q).absNorm:ℝ) ≤ D →
      ∃ t ≥ δ, (t+1:ℕ) ≤ C*projectiveCoverCost e δ T (coeffHeight F) ∧
        let n := e+1
        let s := (t-δ+n).choose n
        let m := (t+n).choose n-s
        ∀ rows : ProjectiveCoverFrame F T A m,
          let I := rowMinorIdeal (projectiveChartEvaluation rows.x t)
          I ≠ ⊥ → ((t:ℝ)*m)*Real.log T - s*Real.log (coeffHeight F) +
            L*((t:ℝ)*m+s) < Real.log I.absNorm

theorem projectiveCover_of_lowerComparison (lower : projectiveMinorLowerComparison) :
    Claim.globalProjectiveCover := by
  apply projectiveCover_of_minorVanishing
  intro K _ _ e δ he hδ E hE D hD A hA
  obtain ⟨L,hL,upper⟩ := projectiveCover_minorUpper K (e+1) δ A hA
  obtain ⟨C,compare⟩ := lower K e δ he hδ E hE D hD A hA L hL
  refine ⟨C,?_⟩
  intro Q T F hom irr big width content
  obtain ⟨t,ht,degree,all⟩ := compare Q T hom irr big width content
  have non : Q ≠ 0 := by
    rintro rfl
    exact irr.ne_zero (by simp [F,geometric])
  refine ⟨t,ht,degree,fun rows ↦ ?_⟩
  by_contra nz
  exact (all rows nz).not_ge (upper Q T hom non (by omega) ht (by linarith) rows nz)

end DimensionGrowth
