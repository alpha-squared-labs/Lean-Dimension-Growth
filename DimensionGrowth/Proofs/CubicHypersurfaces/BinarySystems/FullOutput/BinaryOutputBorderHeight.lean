/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputLift
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import Mathlib.NumberTheory.Height.MvPolynomial

/-! The bordered Hessians are fixed quadratic polynomials in the Segre
coordinates formed from the hyperplane normal, the three-row minors, and
the original coefficients of the cubic. All columns are kept together. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

private abbrev TensorIndex (n : ℕ) := Fin n × Fin n × Fin n
private abbrev SegreIndex (n : ℕ) := Fin n × (Fin 3 → Fin n) × TensorIndex n
private abbrev BorderIndex (n : ℕ) := (Fin 4 → Fin n) × (Fin 3 → Fin n)

variable {k : Type} [Field k] {n : ℕ}

private def hessianTensor (F : Poly k n) (t : TensorIndex n) : k :=
  hessian F (Pi.single t.1 1) t.2.1 t.2.2

private def borderSegre (a : Vec k n) (p : (Fin 3 → Fin n) → k) (F : Poly k n)
    (t : SegreIndex n) : k := a t.1 * (p t.2.1 * hessianTensor F t.2.2)

private def weightedEntry (k : Type) [CommRing k] (c : Fin 4 → Fin n) (r i j : Fin n) :
    MvPolynomial (SegreIndex n) k :=
  ∑ l : Fin 4, C ((-1:k)^l.val) * X (r,c ∘ l.succAbove,c l,i,j)

private theorem weightedEntry_homogeneous {k : Type} [CommRing k] (c : Fin 4 → Fin n) (r i j : Fin n) :
    (weightedEntry k c r i j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ (isHomogeneous_X k _).C_mul _

private theorem weightedEntry_value (a : Vec k n) (p : (Fin 3 → Fin n) → k)
    {F : Poly k n} (hom : F.IsHomogeneous 3) (c : Fin 4 → Fin n) (r i j : Fin n) :
    eval (borderSegre a p F) (weightedEntry k c r i j) =
      a r * hessian F (binaryOutputLift p c) i j := by
  have expand : hessian F (binaryOutputLift p c) =
      ∑ l : Fin 4, ((-1:k)^l.val * p (c ∘ l.succAbove)) • hessian F (Pi.single (c l) 1) := by
    simp only [← cubicHessianMap_apply hom,binaryOutputLift,map_sum,map_smul]
  simp only [weightedEntry,map_sum,map_mul,eval_C,eval_X,expand,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,borderSegre,hessianTensor]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private def borderPolynomial (k : Type) [CommRing k] (t : BorderIndex n) :
    MvPolynomial (SegreIndex n) k :=
  ∑ i : Fin 3, ∑ j : Fin 3, C ((-1:k)^(i.val+j.val)) *
    (let E (u : Fin 3) (x y : Fin 2) := weightedEntry k t.1 (t.2 u)
        (t.2 (binaryComplementPair i x)) (t.2 (binaryComplementPair j y))
     E i 0 0 * E j 1 1 - E i 0 1 * E j 1 0)

private theorem borderPolynomial_homogeneous {k : Type} [CommRing k] (t : BorderIndex n) :
    (borderPolynomial k t).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun _ _ ↦ IsHomogeneous.sum _ _ _ fun _ _ ↦
    IsHomogeneous.C_mul (IsHomogeneous.sub
      ((weightedEntry_homogeneous ..).mul (weightedEntry_homogeneous ..))
      ((weightedEntry_homogeneous ..).mul (weightedEntry_homogeneous ..))) _

private theorem borderPolynomial_value (a : Vec k n) (p : (Fin 3 → Fin n) → k)
    {F : Poly k n} (hom : F.IsHomogeneous 3) (t : BorderIndex n) :
    eval (borderSegre a p F) (borderPolynomial k t) =
      binaryBorder (a ∘ t.2) ((hessian F (binaryOutputLift p t.1)).submatrix t.2 t.2) := by
  simp only [borderPolynomial,binaryBorder,map_sum,map_mul,map_sub,eval_C,weightedEntry_value a p hom,
    Matrix.det_fin_two,Matrix.submatrix_apply,Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The rectangular Segre array satisfies the product bound even if one factor vanishes. -/
theorem segreHeight_le [NumberField k] {ι κ : Type} [Finite ι] [Finite κ]
    (x : ι → k) (y : κ → k) :
    Height.mulHeight (fun t : ι × κ ↦ x t.1 * y t.2) ≤ Height.mulHeight x * Height.mulHeight y := by
  rcases eq_or_ne x 0 with rfl | nx
  · simpa using Height.one_le_mulHeight y
  rcases eq_or_ne y 0 with rfl | ny
  · simpa using Height.one_le_mulHeight x
  exact (Height.mulHeight_fun_mul_eq nx ny).le

/-- Uniform joint height of all bordered restrictions, quadratic in
each of the three original input heights. -/
theorem binaryOutput_border_height (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Vec K n) (p : (Fin 3 → Fin n) → K) (F : Poly K n),
      F.IsHomogeneous 3 →
      Height.mulHeight (fun t : (Fin 4 → Fin n) × (Fin 3 → Fin n) ↦
        binaryBorder (a ∘ t.2) ((hessian F (binaryOutputLift p t.1)).submatrix t.2 t.2)) ≤
        C * (Height.mulHeight a * Height.mulHeight p * coeffHeight F)^2 := by
  classical
  let test (t : TensorIndex n) := ((aeval (R := K) (Pi.single t.1 (1:K))).toLinearMap).comp
    ((pderiv t.2.1).toLinearMap.comp (pderiv t.2.2).toLinearMap)
  obtain ⟨D,hD,upper⟩ := fixedPolynomialFunctionals_height test 3
  obtain ⟨C,hC,evaluate⟩ := Height.mulHeight_eval_le' (borderPolynomial_homogeneous (k := K) (n := n))
  refine ⟨C*D^2,mul_pos hC (pow_pos (zero_lt_one.trans_le hD) _),?_⟩
  intro a p F cubic
  have tensor : Height.mulHeight (hessianTensor F) ≤ D * coeffHeight F := upper F cubic.totalDegree_le
  let v (t : (Fin 3 → Fin n) × TensorIndex n) := p t.1 * hessianTensor F t.2
  have segre : Height.mulHeight (borderSegre a p F) ≤
      D * (Height.mulHeight a * Height.mulHeight p * coeffHeight F) := by
    calc _ ≤ Height.mulHeight a * Height.mulHeight v := segreHeight_le a v
         _ ≤ Height.mulHeight a * (Height.mulHeight p * Height.mulHeight (hessianTensor F)) :=
            mul_le_mul_of_nonneg_left (segreHeight_le p _) (Height.mulHeight_pos _).le
         _ ≤ Height.mulHeight a * (Height.mulHeight p * (D * coeffHeight F)) := by
            gcongr
         _ = _ := by ring
  rw [← funext (borderPolynomial_value a p cubic)]
  exact (evaluate _).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Height.mulHeight_pos _).le segre 2) hC.le).trans_eq (by ring))

end DimensionGrowth
