/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftReductionCertificates
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftPrimeAveraging
public import DimensionGrowth.Sharp.ShiftSmallPool
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ShiftPrimeAveraging. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpCongruence

theorem scale {n : ℕ} (hn : 10 ≤ n) {B : ℝ} (bo : 1 ≤ B) :
    let L := B^(1/5:ℝ)
    let Q := B^(6/5:ℝ)
    ∃ X ≥ (1:ℝ), X ≤ L ∧ ∀ a b k : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ k →
      k*(B/(B/X))^(n-1)*(a*L+b*(L/X)^n*Real.log Q/Q) ≤ k*(a+b*(6*n))*L^n/Q := by
  intro L Q
  let x := L^((n:ℝ)⁻¹)
  have bp := zero_lt_one.trans_le bo
  have lo : 1 ≤ L := Real.one_le_rpow bo (by norm_num)
  have lp := zero_lt_one.trans_le lo
  have xo : 1 ≤ x := Real.one_le_rpow lo (by positivity)
  have xp := zero_lt_one.trans_le xo
  have np : 0 < n := by omega
  have xn : x^n = L := Real.rpow_inv_natCast_pow lp.le np.ne'
  have q : Q = L^6 := by
    dsimp [Q,L]
    rw [←Real.rpow_mul_natCast bp.le]
    norm_num
  have qp : 0 < Q := Real.rpow_pos_of_pos bp _
  have log : Real.log Q ≤ 6*n*x := calc
    Real.log Q = 6*n*Real.log x := by rw [q,←xn,Real.log_pow,Real.log_pow]; push_cast;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos xp]) (by positivity)
  refine ⟨x,xo,(le_self_pow₀ xo np.ne').trans_eq xn,?_⟩
  intro a b k ap b₀ kp
  have red : B/(B/x) = x := by field_simp
  have trueCost : x^(n-1)*L*Q ≤ L^n := calc
    _ ≤ x^n*L*Q := by gcongr; omega
    _ = L^8 := by rw [xn,q]; ring
    _ ≤ _ := pow_le_pow_right₀ lo (by omega)
  have comb : x^(n-1)*(L/x)^n*x = L^n := by
    rw [div_pow,show x^n = x^(n-1)*x by rw [←pow_succ,Nat.sub_add_cancel np]]
    field_simp
  rw [red,mul_add (k*x^(n-1))]
  calc
    _ ≤ k*x^(n-1)*(a*L)+k*x^(n-1)*(b*(L/x)^n*(6*n*x)/Q) := by gcongr
    _ = k*a*(x^(n-1)*L*Q)/Q + k*b*(6*n)*(x^(n-1)*(L/x)^n*x)/Q := by field_simp
    _ ≤ k*a*L^n/Q + k*b*(6*n)*L^n/Q := by rw [comb]; gcongr
    _ = _ := by ring

theorem outside (K : Type) [Field K] [NumberField K] (n : ℕ)
    (D : Submodule K (Vec K n)) (ne : D ≠ ⊤) (B : ℝ) (bo : 1 ≤ B) :
    ∃ x : Vec (𝓞 K) n, emb x ∈ integralBox K n B ∧ emb x ∉ D := by
  have out : ∃ j : Fin n, Pi.single j (1:K) ∉ D := by
    by_contra! all
    apply ne
    apply top_unique
    rw [← (Pi.basisFun K (Fin n)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    simpa [Pi.basisFun_apply] using all j
  obtain ⟨j,hj⟩ := out
  have e : emb (Pi.single j (1:𝓞 K)) = Pi.single j (1:K) := by
    funext i; by_cases h : i=j <;> simp [h,emb]
  refine ⟨Pi.single j 1,⟨fun i ↦ ((Pi.single j 1 : Vec (𝓞 K) n) i).isIntegral_coe,?_⟩,e ▸ hj⟩
  intro i v
  have d : 0 < finrank ℚ K := finrank_pos
  rw [e]
  by_cases h : i=j
  · simpa [h] using bo
  · simpa [h,d.ne'] using zero_le_one.trans bo

theorem liftOutside {K : Type} [Field K] [NumberField K] {n : ℕ} (D : Submodule K (Vec K n))
    (I J : Ideal (𝓞 K)) [I.IsMaximal] [J.IsMaximal] (ne : J ≠ I)
    (x : Vec (𝓞 K) n) (bad : ¬inReduction D J x) :
    ∃ y : Vec (𝓞 K) n, (∀ i, y i ∈ I) ∧ ¬inReduction D J y := by
  have no : ¬ I ≤ J := fun le ↦ ne (Ideal.IsMaximal.eq_of_le inferInstance
    (Ideal.IsMaximal.ne_top inferInstance) le).symm
  have witness : ∃ u ∈ I, u ∉ J := by
    by_contra! h
    exact no (fun _ hu ↦ h _ hu)
  obtain ⟨u,ui,uj⟩ := witness
  let _ := Ideal.Quotient.field J
  let φ := Ideal.Quotient.mk J
  have nonzero : φ u ≠ 0 := fun h ↦ uj ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  refine ⟨u • x,fun i ↦ I.mul_mem_right _ ui,?_⟩
  rw [inReduction_iff_integralPlaneReduction D φ Ideal.mk_ker] at bad ⊢
  rw [show φ ∘ (u • x) = φ u • (φ ∘ x) by ext; simp]
  exact fun h ↦ bad (((integralPlaneReduction D φ).smul_mem_iff nonzero).mp h)

end DimensionGrowth.SharpCongruence
