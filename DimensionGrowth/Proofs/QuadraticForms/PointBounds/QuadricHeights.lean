/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction

/-! Integrality and archimedean size of the discriminant and the two linear
norm coordinates on the original box. -/

@[expose] public noncomputable section
open NumberField MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

/-- An algebraic integer with house at most R (without raising the absolute
values to the degree of its field). -/
def HouseBound {K : Type} [Field K] [NumberField K] (x : K) (R : ℝ) : Prop :=
  IsIntegral ℤ x ∧ ∀ v : InfinitePlace K, v x ≤ R

namespace HouseBound
variable {K : Type} [Field K] [NumberField K] {x y : K} {R S : ℝ}

theorem mono (h : HouseBound x R) (le : R ≤ S) : HouseBound x S := ⟨h.1, fun v ↦ (h.2 v).trans le⟩
theorem add (h : HouseBound x R) (g : HouseBound y S) : HouseBound (x+y) (R+S) :=
  ⟨h.1.add g.1, fun v ↦ (v.val.add_le x y).trans (add_le_add (h.2 v) (g.2 v))⟩
theorem sub (h : HouseBound x R) (g : HouseBound y S) : HouseBound (x-y) (R+S) :=
  ⟨h.1.sub g.1, fun v ↦ (v.val.sub_le_add x y).trans (add_le_add (h.2 v) (g.2 v))⟩
theorem mul (h : HouseBound x R) (g : HouseBound y S) : HouseBound (x*y) (R*S) := by
  refine ⟨h.1.mul g.1, fun v ↦ ?_⟩
  rw [map_mul]
  exact mul_le_mul (h.2 v) (g.2 v) (apply_nonneg ..) ((apply_nonneg v x).trans (h.2 v))
theorem natCast (m : ℕ) : HouseBound (m : K) m :=
  ⟨isIntegral_natCast _ , fun v ↦ (v.map_natCast _).le⟩

theorem of_width (hx : integralWidth x R) (hR : 1 ≤ R) : HouseBound x R := by
  refine ⟨hx.1, fun v ↦ ?_⟩
  have hr : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt hr) (zero_le_one.trans hR)
    ((hx.2 v).trans (by simpa using pow_le_pow_right₀ hR hr))
end HouseBound

/-- The archimedean bound for a homogeneous evaluation also applies over
extensions when the coefficient bounds are given at each infinite place. -/
theorem homogeneousEval_house {K : Type} [Field K] [NumberField K] {n d : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous d) {R H : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R^d)
    (coeffs : ∀ m ∈ F.support, HouseBound (F.coeff m) H) (z : Vec K n)
    (hz : ∀ i, HouseBound (z i) R) :
    HouseBound (eval z F) (((n+d-1).choose d : ℝ)*H*R^d) := by
  classical
  have mon {e : Fin n →₀ ℕ} (he : e ∈ F.support) :
      HouseBound (e.prod (fun i m ↦ z i^m)) (R^d) := by
    refine ⟨?_, ?_⟩
    · exact (integralClosure ℤ K).prod_mem (fun i _ ↦ (integralClosure ℤ K).pow_mem (hz i).1 _)
    intro v
    simp only [Finsupp.prod, map_prod, map_pow]
    rw [hom.degree_eq_sum_deg_support he, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun i _ ↦ pow_le_pow_left₀ (apply_nonneg ..) ((hz i).2 v) _)
  have term {e} (he : e ∈ F.support) := (coeffs e he).mul (mon he)
  have eq : eval z F = ∑ e ∈ F.support, F.coeff e * e.prod (fun i m ↦ z i ^ m) := by
    simpa only [map_sum, eval_monomial] using congrArg (eval z) F.as_sum
  rw [eq]
  refine ⟨(integralClosure ℤ K).sum_mem fun e he ↦ (term he).1, fun v ↦ (v.val.sum_le _ _).trans ?_⟩
  calc
    _ ≤ ∑ _ ∈ F.support, H*R^d := Finset.sum_le_sum fun e he ↦ (term he).2 v
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast homogeneousSupport_card hom)
        (mul_nonneg hH hR)

theorem quadricEval_house {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 2) {R H : ℝ} (hH : 1 ≤ H)
    (coeffs : largeCoefficients F H) (z : Vec K n) (hz : ∀ i, HouseBound (z i) R) :
    HouseBound (eval z F) (((n+1).choose 2 : ℝ)*H*R^2) := by
  simpa only [show n+2-1 = n+1 by omega] using homogeneousEval_house hom
    (zero_le_one.trans hH) (sq_nonneg R) (fun m hm ↦ HouseBound.of_width (coeffs m hm) hH) z hz

theorem smallDirection_house {K : Type} [Field K] [NumberField K] {n : ℕ}
    (u : Fin n → Fin 3) (i : Fin n) : HouseBound (smallDirection (k := K) u i) 2 :=
  (HouseBound.natCast (K := K) (u i).val).mono (S := (2:ℝ)) (by exact_mod_cast Nat.le_of_lt_succ (u i).isLt)

/-- Uniform bounds for both norm coordinates. H controls the integral
coefficients and B controls the house of the original coordinates. -/
theorem quadricNorm_house {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n}
    (P : QuadricFrame F) (hom : F.IsHomogeneous 2) {B H : ℝ} (hB : 2 ≤ B) (hH : 1 ≤ H)
    (coeffs : largeCoefficients F H) {z : Vec K n} (hz : ∀ i, HouseBound (z i) B) :
    let V := max 1 ((n+1).choose 2 : ℝ) * H * (2*B)^2
    HouseBound P.disc (15*V^2) ∧ HouseBound (P.normX z) (15*V^2) ∧
      HouseBound (P.normY z) (15*V^2) := by
  intro V
  have val {x : Vec K n} (h : ∀ i, HouseBound (x i) (2*B)) : HouseBound (eval x F) V :=
    (quadricEval_house hom hH coeffs x h).mono
      (by dsimp [V]; gcongr; exact le_max_right ..)
  have hu (i) := (smallDirection_house (K := K) P.first i).mono hB
  have hv (i) := (smallDirection_house (K := K) P.second i).mono hB
  have size {x : Vec K n} (h : ∀ i, HouseBound (x i) B) : HouseBound (eval x F) V :=
    val (fun i ↦ (h i).mono (by linarith))
  have polar {x y : Vec K n} (hx : ∀ i, HouseBound (x i) B) (hy : ∀ i, HouseBound (y i) B) :
      HouseBound (P.form x y) (3*V) := by
    rw [P.polar_value]
    apply ((val (x := x+y) (fun i ↦ ((hx i).add (hy i)).mono (by linarith))).sub (size hx)
      |>.sub (size hy)).mono
    ring_nf
    rfl
  have a := size hu
  have c := size hv
  have b := polar hu hv
  have xu := polar hu hz
  have xv := polar hv hz
  have oneV : 1 ≤ V := by
    apply one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_max_left ..) hH)
    apply one_le_pow₀
    linarith
  refine ⟨?_, ?_, xu.mono ?_⟩
  · rw [QuadricFrame.disc, sq]
    exact ((b.mul b).sub (((HouseBound.natCast (K := K) 4).mul a).mul c)).mono (by push_cast; nlinarith [sq_nonneg V])
  · change HouseBound (P.b * P.form P.u z - 2*P.a*P.form P.v z) _
    exact ((b.mul xu).sub (((HouseBound.natCast (K := K) 2).mul a).mul xv)).mono (by push_cast; nlinarith)
  · nlinarith [mul_nonneg (by linarith : 0 ≤ V-1) (by linarith : 0 ≤ V)]

end DimensionGrowth
