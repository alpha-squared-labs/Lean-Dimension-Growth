/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationResultant
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationContent
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeSiegel
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHeights
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import Mathlib.Algebra.Polynomial.Lifts

/-! An integral representative of a projective tuple of polynomial
coefficients, and the norm bound for its common Bézout constant. -/

@[expose] public noncomputable section
open NumberField Module
namespace DimensionGrowth

def polynomialArray {R α : Type*} [Semiring R] (g : α → Polynomial R) (d : ℕ) :
    α × Fin (d+1) → R := fun j ↦ (g j.1).coeff j.2

theorem balancedPolynomialTuple (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1:ℝ), ∀ m d : ℕ, ∀ g : Fin m → Polynomial K, (∀ j, (g j).natDegree ≤ d) →
      polynomialArray g d ≠ 0 → ∃ (a : Kˣ) (G : Fin m → Polynomial (𝓞 K)),
        (∀ j, (G j).map (algebraMap (𝓞 K) K) = Polynomial.C (a:K) * g j) ∧
        (∀ j, (G j).natDegree ≤ d) ∧
        ∀ j l (v : InfinitePlace K), v ((G j).coeff l : K) ≤ c * Height.mulHeight (polynomialArray g d) := by
  classical
  obtain ⟨c,hc,balanced⟩ := balancedIntegralTuple K
  refine ⟨c,hc,?_⟩
  intro m d g deg nz
  let e := Fintype.equivFin (Fin m × Fin (d+1))
  let x := polynomialArray g d
  have n : x ∘ e.symm ≠ 0 := fun h ↦ nz (funext fun i ↦ by simpa [Function.comp_def] using congrFun h (e i))
  obtain ⟨a,box⟩ := balanced _ _ n
  rw [Height.mulHeight_comp_equiv] at box
  let H := c * Height.mulHeight x
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hc (Height.one_le_mulHeight _)
  have entries (j l) : HouseBound ((a:K)*(g j).coeff l) H := by
    by_cases le : l ≤ d
    · let i : Fin m × Fin (d+1) := (j,⟨l,by omega⟩)
      have width : integralWidth ((a:K)*x i) H := by
        refine ⟨?_,fun v ↦ ?_⟩
        · simpa only [Pi.smul_apply,Units.smul_def,smul_eq_mul,Function.comp_apply,Equiv.symm_apply_apply]
            using box.1 (e i)
        · simpa only [Pi.smul_apply,Units.smul_def,smul_eq_mul,Function.comp_apply,Equiv.symm_apply_apply]
            using box.2 (e i) v
      exact HouseBound.of_width width hH
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (deg j) (by omega)),mul_zero]
      exact ⟨isIntegral_zero,fun v ↦ by rw [map_zero]; exact zero_le_one.trans hH⟩
  let ι := algebraMap (𝓞 K) K
  have lift (j : Fin m) : ∃ G : Polynomial (𝓞 K), G.map ι = Polynomial.C (a:K) * g j := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro l
    rw [Polynomial.coeff_C_mul]
    exact ⟨⟨_,(entries j l).1⟩,rfl⟩
  choose G model using lift
  refine ⟨a,G,model,fun j ↦ ?_,fun j l v ↦ ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (f := ι) RingOfIntegers.coe_injective,model]
    exact (Polynomial.natDegree_C_mul_le ..).trans (deg j)
  · have id := congrArg (fun P : Polynomial K ↦ P.coeff l) (model j)
    simp only [Polynomial.coeff_map,Polynomial.coeff_C_mul] at id
    change ((G j).coeff l : K) = (a:K) * (g j).coeff l at id
    rw [id]; exact (entries j l).2 v

private def integralAbs {K : Type} [Field K] [NumberField K] (v : InfinitePlace K) :
    AbsoluteValue (𝓞 K) ℝ where
  toFun x := v (x:K)
  map_mul' x y := map_mul v (x:K) y
  nonneg' x := apply_nonneg v _
  eq_zero' x := by simp
  add_le' x y := v.val.add_le (x:K) y

theorem polynomialTuple_bezout_norm (K : Type) [Field K] [NumberField K] (m d : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (g : Fin m → Polynomial (𝓞 K)) (H : ℝ), 1 ≤ H →
      (∀ i, (g i).natDegree ≤ d) → (∀ i j (v : InfinitePlace K), v ((g i).coeff j : K) ≤ H) →
      (∀ t : Alg K, ∃ j, ((g j).map (algebraMap (𝓞 K) (Alg K))).eval t ≠ 0) →
      ∃ (r : 𝓞 K) (u : Fin m → Polynomial (𝓞 K)), r ≠ 0 ∧ ∑ i, u i*g i = Polynomial.C r ∧
        ((Ideal.span {r}).absNorm : ℝ) ≤ C * H^((2*d+1)*finrank ℚ K) := by
  let deg := 2*d+1
  let A : ℝ := (deg.factorial : ℝ)*((m:ℝ)*(d+1)+1)^deg
  let k := finrank ℚ K
  refine ⟨max 1 (A^k),le_max_left ..,?_⟩
  intro g H hH degree house free
  let ι := algebraMap (𝓞 K) (Alg K)
  have inj : Function.Injective ι := by
    dsimp [ι]; rw [IsScalarTower.algebraMap_eq (𝓞 K) K (Alg K)]
    exact (algebraMap K _).injective.comp RingOfIntegers.coe_injective
  obtain ⟨r,nr,⟨u,id⟩,arch⟩ := boundedIntegralResultant ι inj g degree free
  have h (v : InfinitePlace K) : v (r:K) ≤ A * H^deg := by
    simpa only [A,deg,mul_pow,mul_assoc,show (integralAbs v) r = v (r:K) from rfl]
      using arch (integralAbs v) H hH (fun i j ↦ house i j v)
  refine ⟨r,u,nr,id,?_⟩
  rw [absNorm_span_eq_abs_fieldNorm,← InfinitePlace.prod_eq_abs_norm]
  calc
    _ ≤ ∏ v : InfinitePlace K, (A*H^deg)^v.mult := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (h v) _)
    _ = A^k * H^(deg*k) := by rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,mul_pow,pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans hH) _)

end DimensionGrowth
