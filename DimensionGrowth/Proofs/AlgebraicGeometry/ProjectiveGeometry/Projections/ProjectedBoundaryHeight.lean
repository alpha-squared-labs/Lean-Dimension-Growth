/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.BoundarySplittingPrime
public import DimensionGrowth.Proofs.Algebra.Polynomials.BoundaryFactorProduct
public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.BoundaryRootMultiplicity

/-! Lower bound for the weighted height of the projected plane equation.
The degree and rational multiplicity are those of its actual top form.
The constants are uniform in the splitting extension, prime and equation. -/

public noncomputable section
open NumberField Polynomial Matrix Module
open scoped Classical BigOperators
namespace DimensionGrowth

/-- The boundary of a projected curve in one affine chart, expressed
at a prime of a splitting field. J is the extension of the base prime,
so a ramified prime retains its entire ramification index. -/
@[expose] def projectedBoundaryChart {K : Type} [Field K] [NumberField K]
    (p : K[X]) (P : Ideal (Integers K)) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
    (Q : Ideal (Integers E)) (_ : Q.IsPrime) (_ : Q.LiesOver P),
    Q ≠ ⊥ ∧ (p.map (algebraMap K E)).Splits ∧
    let S := Localization.AtPrime Q
    let ψ := Localization.mapToFractionRing E Q.primeCompl S Q.primeCompl_le_nonZeroDivisors
    let J := (P.map (algebraMap (Integers K) (Integers E))).map (algebraMap (Integers E) S)
    ∃ A : Matrix (Fin 2) (Fin 3) S, ∀ x : E, (p.map (algebraMap K E)).IsRoot x →
      ∃ z : Vec S 3, z 0^2 ∈ J ∧ z 1^2 ∈ J ∧ IsUnit ((A *ᵥ z) 1) ∧
        x*ψ ((A *ᵥ z) 1) = ψ ((A *ᵥ z) 0)

/-- Dehomogenize the highest binary part in the chosen affine chart. -/
@[expose] def planeBoundaryPolynomial {K : Type} [Field K] [NumberField K] (g : Poly (Integers K) 2) : K[X] :=
  MvPolynomial.aeval ![X,1] (MvPolynomial.map (algebraMap (Integers K) K)
    (MvPolynomial.homogeneousComponent g.totalDegree g))

/-- If rational boundary points have relative height at least P^β / A,
the weighted height gains P^((e-j)/4 + βj), where j is the number of
rational roots counted with multiplicity. All roots are in the chart. -/
theorem projectedBoundary_weightedHeight (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 ≤ A) :
    ∃ C ≥ (1:ℝ), ∀ (g : Poly (Integers K) 2) (T : ℝ), 2 ≤ g.totalDegree → g.totalDegree ≤ 4 →
      let p := planeBoundaryPolynomial g
      p.natDegree = g.totalDegree → ∀ (P : Ideal (Integers K)) [P.IsPrime], P ≠ ⊥ →
      projectedBoundaryChart p P → ∀ β : ℝ,
      (∀ x : K, p.IsRoot x → (P.absNorm:ℝ)^β ≤ A*Height.mulHeight₁ x) →
      (P.absNorm:ℝ)^(((g.totalDegree:ℝ)-p.roots.card)/4+β*p.roots.card) ≤ C*weightedCoefficientHeight g T := by
  choose D hD factorHeight using fun i : Fin 3 ↦ boundaryFactor_atSplittingPrime K
    (m := i.val+2) (by omega) (by omega)
  let W := max A (∑ i, D i)
  have Aw : A ≤ W := le_max_left ..
  have hW := hA.trans Aw
  let C := W^4 * 2^(finrank ℚ K*4)
  refine ⟨C,one_le_mul_of_one_le_of_one_le (one_le_pow₀ hW) (one_le_pow₀ (by norm_num)),?_⟩
  intro g T lo hi p degree P _ nP chart β linear
  have np : p ≠ 0 := fun z ↦ by simp [z] at degree; omega
  have ng : g ≠ 0 := fun z ↦ by simp [z] at lo
  have norm : 0 < (P.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nP))
  obtain ⟨α,n,f,a,na,roots,irrs,ds,eq⟩ := boundaryPolynomial_factors p np
  have hom : p.homogenize g.totalDegree = MvPolynomial.map (algebraMap (Integers K) K)
      (MvPolynomial.homogeneousComponent g.totalDegree g) :=
    homogenize_eq_of_isHomogeneous ((MvPolynomial.homogeneousComponent_mem g.totalDegree g).map _) rfl
  obtain ⟨E,_,_,_,Q,_,_,nQ,split,M,above⟩ := chart
  have higher (i : Fin n) : (P.absNorm:ℝ)^(((f i).natDegree:ℝ)/4) ≤ W*(f i).mulHeight := by
    obtain ⟨irr,lower,div⟩ := irrs i
    have upper := (natDegree_le_of_dvd div np).trans (degree.le.trans hi)
    let k : Fin 3 := ⟨(f i).natDegree-2,by omega⟩
    have kdeg : (f i).natDegree = k.val+2 := by dsimp [k]; omega
    let κ := algebraMap K E
    have divides := Polynomial.map_dvd κ div
    have splitFactor := split.of_dvd ((Polynomial.map_ne_zero_iff κ.injective).mpr np) divides
    have bound := factorHeight k (f i) irr kdeg P nP E Q nQ splitFactor M (fun x hx ↦ above x
      (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hx).trans divides)))
    have Dw : D k ≤ W := (Finset.single_le_sum (fun i _ ↦ zero_le_one.trans (hD i))
      (Finset.mem_univ k)).trans (le_max_right ..)
    rw [← kdeg] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right Dw (f i).mulHeight_pos.le)
  have bound := boundaryFactorProduct_weightedHeight α f (fun i ↦ (irrs i).1.ne_zero) ng T a na
    (ds.trans degree) (eq ▸ hom) norm (zero_le_one.trans hW) (zero_le_one.trans hW)
    (fun i ↦ (linear (α i) (roots i)).trans (mul_le_mul_of_nonneg_right Aw (Height.mulHeight₁_pos _).le)) higher
  have count : n ≤ ∑ i, (f i).natDegree := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (show 1 ≤ (f i).natDegree by have := (irrs i).2.1; omega))
  have small : p.roots.card+n ≤ 4 := (Nat.add_le_add_left count _).trans ((ds.trans degree).le.trans hi)
  have scale : W^p.roots.card*W^n * 2^(finrank ℚ K*g.totalDegree) ≤ C := by
    rw [← pow_add]
    exact mul_le_mul (pow_le_pow_right₀ hW small) (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hi))
      (by positivity) (pow_nonneg (zero_le_one.trans hW) _)
  have Mpos : 0 ≤ weightedCoefficientHeight g T := (Height.mulHeight_pos _).le.trans (leadingPart_le_weightedHeight g ng T)
  exact bound.trans (mul_le_mul_of_nonneg_right scale Mpos)

end DimensionGrowth
