/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.AffineChartGridHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames

/-! Coefficient height of the residual quadric obtained from an actual
point of the second hyperplane. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
namespace DimensionGrowth

private theorem integralWidth_product {K : Type} [Field K] [NumberField K] {s t : K} {S T : ℝ}
    (hS : 0 ≤ S) (hs : integralWidth s S) (ht : integralWidth t T) :
    integralWidth (s*t) (S*T) := by
  refine ⟨hs.1.mul ht.1,fun w ↦ ?_⟩
  rw [map_mul,mul_pow]
  exact mul_le_mul (hs.2 w) (ht.2 w) (pow_nonneg (apply_nonneg ..) _) hS

/-- The residual is homogeneous of degrees one in F, one in the first
normal a and two in the actual box vector b. Balancing the first two
inputs and recovering the quadratic from a fixed grid gives the
corresponding height bound in the original coordinates. -/
theorem traceResidualQuadric_height (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (a b : Vec K n) (B : ℝ), F.IsHomogeneous 3 → a ≠ 0 →
      1 ≤ B → b ∈ integralBox K n B →
      coeffHeight (traceResidualQuadric F a b) ≤ C*coeffHeight F*Height.mulHeight a*B^2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let r := finrank ℚ K
  let N := ((m+1:ℕ):ℝ)^r
  let R := (2:ℝ)^r
  have oneN : 1 ≤ N := one_le_pow₀ (by exact_mod_cast Nat.succ_pos m)
  have oneR : 1 ≤ R := one_le_pow₀ (by norm_num)
  obtain ⟨g,hg,grid⟩ := affineChartGrid_height K m 2
  obtain ⟨p,hp,polarWidth⟩ := cubicPolar_width K (m+1)
  obtain ⟨f,hf,coeffs⟩ := cubicFrame_balanceCoefficients K
  obtain ⟨l,hl,normalize⟩ := balancedIntegralTuple K
  let M := N*p*R^2
  have oneM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le oneN hp) (one_le_pow₀ oneR)
  let C := g*R*M*f*l
  have oneC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hg oneR) oneM) hf) hl
  refine ⟨C,zero_lt_one.trans_le oneC,?_⟩
  intro F a b B cubic na unit box
  obtain ⟨s,sc⟩ := coeffs (m+1) F
  obtain ⟨t,fitA⟩ := normalize (m+1) a na
  let F' := (s:K) • F
  let a' := (t:K) • a
  let H := f*coeffHeight F
  let A := l*Height.mulHeight a
  let T := M*H*A*B^2
  have uH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hf (Height.one_le_mulHeight _)
  have uA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hl (Height.one_le_mulHeight _)
  have uT : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le oneM uH) uA) (one_le_pow₀ unit)
  have Fhom : F'.IsHomogeneous 3 := by
    change ((s:K) • F).IsHomogeneous 3
    rw [smul_eq_C_mul]
    exact cubic.C_mul _
  have abox : a' ∈ integralBox K (m+1) A := fitA
  let Q := traceResidualQuadric F a b
  let Q' := traceResidualQuadric F' a' b
  have scaled (x : Vec K (m+1)) : eval x Q' = ((s:K)*(t:K))*eval x Q := by
    have deriv (v : Vec K (m+1)) : polar F' v = (s:K) • polar F v := by
      simp only [F',polar,smul_eq_C_mul,pderiv_C_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm ..)
    simp only [Q',Q,traceResidualQuadric_value,a',smul_dotProduct,deriv,smul_eq_C_mul,map_mul,eval_C,smul_eq_mul]
    ring
  let values (z : Fin m → Fin 3) := eval (affineChartGridPoint K z) Q
  have samples (z : Fin m → Fin 3) : integralWidth (((s:K)*(t:K))*values z) (R*T) := by
    let x := affineChartGridPoint K z
    have small (d : ℕ) (hd : d ≤ 2) : integralWidth (d:K) R := by
      refine ⟨isIntegral_natCast d,fun w ↦ ?_⟩
      rw [w.map_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg d) (by exact_mod_cast hd : (d:ℝ) ≤ 2) r
    have coord (i : Fin (m+1)) : integralWidth (x i) R := by
      cases i using Fin.lastCases with
      | last => rw [show x (Fin.last m) = 1 from Fin.snoc_last ..]; simpa using small 1 (by decide)
      | cast i => simpa [x,affineChartGridPoint] using small (z i).val (by omega)
    have xb : x ∈ integralBox K (m+1) R := ⟨fun i ↦ (coord i).1, fun i ↦ (coord i).2⟩
    have nA := zero_le_one.trans uA
    have nH := zero_le_one.trans uH
    have nB := zero_le_one.trans unit
    have nR := zero_le_one.trans oneR
    have dotB := integralDot_width nA nB abox box
    have dotX := integralDot_width nA nR abox xb
    have valX := polarWidth F' Fhom nH nR nB sc x b xb box
    have valB := polarWidth F' Fhom nH nB nR sc b x box xb
    have t₁ : integralWidth ((a' ⬝ᵥ b)*eval x (polar F' b)) T := by
      convert integralWidth_product (mul_nonneg (mul_nonneg (zero_le_one.trans oneN) nA) nB) dotB valX using 1
      dsimp only [T,M,N,r]
      ring
    have t₂ : integralWidth ((a' ⬝ᵥ x)*eval b (polar F' x)) T := by
      convert integralWidth_product (mul_nonneg (mul_nonneg (zero_le_one.trans oneN) nA) nR) dotX valB using 1
      dsimp only [T,M,N,r]
      ring
    have neg : integralWidth (-((a' ⬝ᵥ x)*eval b (polar F' x))) T :=
      ⟨t₂.1.neg,fun w ↦ by
        change w.val (-_)^_ ≤ T
        rw [w.val.map_neg]
        exact t₂.2 w⟩
    change integralWidth (((s:K)*(t:K))*eval x Q) _
    rw [← scaled,show Q' = _ from rfl,traceResidualQuadric_value,sub_eq_add_neg]
    exact integralWidth_add_same (zero_le_one.trans uT) t₁ neg
  have bnd := height_of_integralWidth (fun z ↦ ((s:K)*(t:K))*values z)
    (one_le_mul_of_one_le_of_one_le oneR uT) samples
  change Height.mulHeight (((s:K)*(t:K)) • values) ≤ R*T at bnd
  rw [Height.mulHeight_smul_eq_mulHeight _ (mul_ne_zero s.ne_zero t.ne_zero)] at bnd
  have restore := grid Q (traceResidualQuadric_homogeneous cubic a b)
  exact restore.trans ((mul_le_mul_of_nonneg_left bnd (zero_le_one.trans hg)).trans_eq (by
    dsimp only [C,T,H,A]; ring))

end DimensionGrowth
