/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPolynomialHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import TauCeti.NumberTheory.Height.Finsupp

/-! The Hessian sampled at fixed rational coordinate vectors is a
rational matrix on the coefficient vector. The height of that fixed
matrix after extension is its rational height to the field degree. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem coefficientHeight_extension {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {n : ℕ} (F : Poly K n) :
    coeffHeight (MvPolynomial.map (algebraMap K L) F) = coeffHeight F^finrank K L := by
  classical
  let G := MvPolynomial.map (algebraMap K L) F
  have supp : G.support = F.support := support_map_of_injective F (algebraMap K L).injective
  have h : coeffHeight G = Height.mulHeight (fun i : F.support ↦ G.coeff i.val) :=
    Finsupp.mulHeight_eq_of_support_subset G.coeff _ supp.subset
  rw [h]
  simpa only [G,coeff_map,Function.comp_def,coeffHeight] using
    relativeTupleHeight_extension (E := L) (fun i : F.support ↦ F.coeff i.val)

theorem hessianSamples_map {K L : Type} [Field K] [Field L] (φ : K →+* L)
    {n : ℕ} (F : Poly K n) (x : Vec K n) (p q : Fin n) :
    hessian (MvPolynomial.map φ F) (φ ∘ x) p q = φ (hessian F x p q) := by
  change eval _ (pderiv p (pderiv q _)) = φ (eval x (pderiv p (pderiv q F)))
  rw [pderiv_map,pderiv_map,MvPolynomial.map_eval]

/-- Simultaneous Hessian samples at fixed rational points with fixed
coordinate pairs. The estimate is uniform for all fields and all cubics. -/
theorem rationalHessianSamples_height {n : ℕ} {ι : Type} [Fintype ι] (v : ι → Vec ℚ n)
    (u w : ι → Fin n) :
    ∃ c ≥ (1:ℝ), ∀ (L : Type) [Field L] [NumberField L] (F : Poly L n), F.totalDegree ≤ 3 →
      Height.mulHeight (fun i ↦ hessian F (algebraMap ℚ L ∘ v i) (u i) (w i)) ≤
        c^finrank ℚ L * coeffHeight F := by
  classical
  let D : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le 3).toFinset
  let _ : Nonempty D := ⟨⟨0,by simp [D]⟩⟩
  let A (j : ι × D) := hessian (monomial j.2.val 1) (v j.1) (u j.1) (w j.1)
  let c : ℝ := Nat.card D * Height.mulHeight A
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.card_pos (α := D)) (Height.one_le_mulHeight _)
  refine ⟨c,hc,?_⟩
  intro L _ _ F hd
  let φ := algebraMap ℚ L
  let f (i) := ((aeval (R := L) (φ ∘ v i)).toLinearMap).comp
    ((pderiv (u i)).toLinearMap.comp (pderiv (w i)).toLinearMap)
  have support : F.support ⊆ D := by
    intro m hm
    simpa only [D,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
      Finsupp.sum_fintype m (fun _ a ↦ a) (fun _ ↦ rfl)] using (le_totalDegree hm).trans hd
  let x (m : D) := F.coeff m.val
  have height : Height.mulHeight x = coeffHeight F := (Finsupp.mulHeight_eq_of_support_subset F.coeff D support).symm
  have expansion : F = ∑ m : D, x m • monomial m.val 1 := by
    simp only [x,smul_monomial,smul_eq_mul,mul_one]
    rw [Finset.sum_coe_sort D (fun m ↦ monomial m (F.coeff m))]
    exact F.as_sum.trans (Finset.sum_subset support fun m _ out ↦ by simp [notMem_support_iff.mp out])
  have row (i) (m : D) : f i (monomial m.val 1) = φ (A (i,m)) := by
    change hessian (monomial m.val 1) (φ ∘ v i) (u i) (w i) = _
    simpa only [map_monomial,map_one] using hessianSamples_map φ (monomial m.val 1) (v i) (u i) (w i)
  have value (i) : hessian F (φ ∘ v i) (u i) (w i) = ∑ m : D, (φ ∘ A) (i,m) * x m := by
    change f i F = _
    simpa only [map_sum,map_smul,smul_eq_mul,row,Function.comp_apply,mul_comm] using congrArg (f i) expansion
  rw [funext value]
  have eval := Height.mulHeight_linearMap_apply_le (φ ∘ A) x
  rw [relativeTupleHeight_extension,NumberField.totalWeight_eq_finrank,height,← mul_pow] at eval
  exact eval

/-- A relative field bound with constant c^[L:ℚ] gives one constant
c^[K:ℚ] after normalizing each plane height from L to the base K. -/
theorem normalizePlaneEstimate {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] {n : ℕ} (F : Poly K n) (A H : Submodule L (Vec L n))
    (c q : ℝ) (cp : 0 ≤ c)
    (bound : planeHeight A ≤ c^finrank ℚ L * coeffHeight (MvPolynomial.map (algebraMap K L) F)^q * planeHeight H) :
    planeHeight A^((finrank K L:ℝ)⁻¹) ≤ c^finrank ℚ K * coeffHeight F^q * planeHeight H^((finrank K L:ℝ)⁻¹) := by
  let d := finrank K L
  have nd : d ≠ 0 := finrank_pos.ne'
  have hp : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have commute : (coeffHeight F^q)^d = (coeffHeight F^d)^q := by
    rw [← Real.rpow_mul_natCast hp,← Real.rpow_natCast_mul hp,mul_comm q]
  have hh : 0 ≤ planeHeight H := (Height.mulHeight_pos _).le
  apply le_of_pow_le_pow_left₀ nd (mul_nonneg (mul_nonneg (pow_nonneg cp _) (Real.rpow_nonneg hp _))
    (Real.rpow_nonneg hh _))
  have J (U : Submodule L (Vec L n)) : (planeHeight U^((finrank K L:ℝ)⁻¹))^d = planeHeight U :=
    Real.rpow_inv_natCast_pow (Height.mulHeight_pos _).le nd
  rw [mul_pow,mul_pow,← pow_mul,finrank_mul_finrank ℚ K L,commute,J A,J H]
  rwa [coefficientHeight_extension] at bound

theorem map_coordinateAxis {K L : Type} [Field K] [Field L] (φ : K →+* L) {n : ℕ} (i : Fin n) :
    φ ∘ Pi.single i (1:K) = Pi.single i (1:L) := by
  funext j
  by_cases h : j = i <;> simp [h,Function.comp_apply,Pi.single_eq_of_ne]

end DimensionGrowth
