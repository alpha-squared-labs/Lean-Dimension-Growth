/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Statements.Flags

/-! The arithmetic part of `Claim.eightVariableHessian`. The only remaining input after the
height calculation is the geometric generic-rank alternative. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- If the original integral box has no nonzero vertex direction, the
height of the full vertex pays one box width for each vertex coordinate. -/
theorem shortFree_vertexHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D ≥ (1:ℝ), ∀ (F : Poly K n) (A B : ℝ), 1 ≤ A → 0 ≤ B → shortFree F (A*B) →
      B^(n-effective F) ≤ D*planeHeight (kernelSpace F) := by
  obtain ⟨D,one,mins⟩ := latticeMinima K n
  refine ⟨D,one,?_⟩
  intro F A B hA hB short
  let V := kernelSpace F
  let M := Fintype.linearCombination K fun i ↦ pderiv i F
  have eq : V = M.ker := by rw [show V=Submodule.span K (vertex F) from rfl,(vertex_kernel_rank F).1,Submodule.span_eq]
  have total : effective F + finrank K V = n := eq ▸ (vertex_kernel_rank F).2
  have empty : integralBoxSpan V B = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro x ⟨mem,integral,size⟩
    apply short x
    refine ⟨?_,integral,fun i v ↦ (size i v).trans (le_mul_of_one_le_left hB hA)⟩
    rw [(vertex_kernel_rank F).1]
    exact eq ▸ mem
  have lower (i : Fin (finrank K V)) : B ≤ relMinimum V (i.val+1) := by
    by_contra! small
    have rank := rank_of_relMinimum_lt V i.isLt small
    change i.val+1 ≤ finrank K (integralBoxSpan V B) at rank
    rw [empty,finrank_bot] at rank
    omega
  calc
    _ = ∏ _ : Fin (finrank K V), B := by rw [Fin.prod_const]; congr 1; omega
    _ ≤ ∏ i : Fin (finrank K V), relMinimum V (i.val+1) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hB) (fun i _ ↦ lower i)
    _ ≤ _ := (mins V).2.1

private theorem eightHessian_exponent {A B T J V c D : ℝ} (two : 2 ≤ B)
    (coef : 0 ≤ T) (pos : 0 ≤ J) (one : 1 ≤ c) (lattice : 1 ≤ D)
    (det : J^2*V^2 ≤ c*T^8) (long : B^2 ≤ D*V) (low : T ≤ A*B^(19/25:ℝ)) :
    J ≤ (D*c*A^4)*B^(26/25:ℝ) := by
  have bp : 0 < B := by linarith
  have cp := zero_le_one.trans one
  have dp := zero_le_one.trans lattice
  have jv : J*V ≤ c*T^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg cp (pow_nonneg coef _))
    rw [mul_pow,mul_pow,← pow_mul]
    exact det.trans (mul_le_mul_of_nonneg_right (by nlinarith : c ≤ c^2) (pow_nonneg coef _))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos bp)
  calc
    J * B^2 ≤ J*(D*V) := mul_le_mul_of_nonneg_left long pos
    _ = D*(J*V) := by ring
    _ ≤ D*(c*(A*B^(19/25:ℝ))^4) := mul_le_mul_of_nonneg_left
      (jv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ coef low _) cp)) dp
    _ = (D*c*A^4)*B^(26/25:ℝ)*B^2 := by
      have exp : B^((19/25:ℝ)*(4:ℕ)) = B^(26/25:ℝ)*B^2 := by
        rw [← Real.rpow_natCast B 2,← Real.rpow_add bp]
        norm_num
      rw [mul_pow,← Real.rpow_mul_natCast bp.le,exp]
      ring

/-- For any geometric rank-eight witness the rational hyperplane satisfies
both original height estimates. Only the span is allowed to be geometric. -/
theorem eightVariableHessian_rankHeight (input : Claim.hessianFlagHeight)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A₀ : ℝ) (hn : 10 ≤ n) (factor : 1 ≤ A₀) :
    ∃ C : ℝ, ∀ (F : Poly K n) (B : ℝ) (H : Submodule K (Vec K n)) (A S : Submodule (Alg K) (Vec (Alg K) n))
      (R : ℕ), effective F = 8 → geoForm 3 F → 2 ≤ B → shortFree F (A₀*B) → coeffHeight F ≤ A₀*B^(19/25:ℝ) →
      normalFlag (geometric F) A S (baseSpace H) R → finrank (Alg K) S+3=n →
      (∃ x, 8 ≤ (hessian (geometric F) x).rank) →
      planeHeight H^2*planeHeight (kernelSpace F)^2 ≤ C*coeffHeight F^8 ∧
        planeHeight H ≤ C*B^(26/25:ℝ) := by
  obtain ⟨h,height⟩ := input K n
  obtain ⟨D,one,lower⟩ := shortFree_vertexHeight K n
  let c := max 1 h
  let C := max c (D*c*A₀^4)
  refine ⟨C,?_⟩
  intro F B H A S R essential geo two free low flag span generic
  obtain ⟨x,rank⟩ := generic
  obtain ⟨y,hi⟩ := hessianRank_groundWitness (algebraMap K (Alg K)) F x rank
  have point : (hessian F y).rank = 8 := ((hessianRank_le_effective geo.1 y).trans_eq essential).antisymm hi
  have dim := flag.2.2.1
  rw [baseSpace_finrank] at dim
  have drop (v : Vec K n) (hv : v ∈ H) : (hessian F v).rank ≤ 6 := by
    apply (hessianRank_extendPoint (algebraMap K (Alg K)) F v).trans
    exact normalFlag_onHyperplane_hessianRank (geo.1.map _) flag span _ (Submodule.subset_span ⟨v,hv,rfl⟩)
  have det := height F H 8 6 geo essential dim ⟨y,point⟩ drop (by decide)
  have coeff : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have cBound : planeHeight H^2*planeHeight (kernelSpace F)^2 ≤ c*coeffHeight F^8 := by
    rw [mul_comm]
    exact det.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg coeff _))
  have width : B^2 ≤ D*planeHeight (kernelSpace F) := by
    have saved := lower F A₀ B factor (by linarith) free
    rw [essential] at saved
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ B) (show 2 ≤ n-8 by omega)).trans saved
  exact ⟨cBound.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg coeff _)),
    (eightHessian_exponent two coeff (Height.mulHeight_pos _).le (le_max_left ..) one cBound width low).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by linarith) _))⟩

/-- The remaining geometric alternative can be checked wholly over the
algebraic closure before choosing any prime or any arithmetic height cutoff. -/
theorem eightVariableHessian_of_rankAlternative (input : Claim.hessianFlagHeight)
    (geom : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → ∀ (F : Poly K n),
      effective F = 8 → geoForm 3 F → singularCodim F 3 →
      ∀ (A S H : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ), normalFlag (geometric F) A S H R →
      finrank (Alg K) S+3=n →
      (R=3 ∨ (R=4 ∧ (∃ E, oneBinaryOutput (geometric F) E S H) ∧ ¬polarTest (geometric F) A S H)) →
      spanCase F 4 ∨ ∃ x, 8 ≤ (hessian (geometric F) x).rank) : Claim.eightVariableHessian := by
  intro K _ _ n A₀ hn a
  obtain ⟨C,bound⟩ := eightVariableHessian_rankHeight input K n A₀ hn a
  refine ⟨C,?_⟩
  intro F B H A S R eff geo codim two free low flag width _positive model
  exact (geom K n hn F eff geo codim A S _ R flag width model).imp_right
    (bound F B H A S R eff geo two free low flag width)

end DimensionGrowth
