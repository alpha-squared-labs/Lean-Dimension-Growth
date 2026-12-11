/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.RestrictedPencilSampleHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputChart
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian

/-! Original coordinate samples of the Hessian on a given hyperplane.
Their relative height costs one copy of the normal height. Evaluating
a second normal on the samples recovers all two-row minors. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial Height
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def normalPairDirection (a : Vec k n) (j : Fin 2 → Fin n) : Vec k n :=
  a (j 0) • Pi.single (j 1) 1-a (j 1) • Pi.single (j 0) 1

theorem normalPairDirection_dot (a t : Vec k n) (j : Fin 2 → Fin n) :
    t ⬝ᵥ normalPairDirection a j=rowMinor (Matrix.of ![a,t]) j := by
  rw [normalPairDirection,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_single_one,
    dotProduct_single_one,rowMinor,Matrix.det_fin_two]
  change a (j 0)*t (j 1)-a (j 1)*t (j 0)=a (j 0)*t (j 1)-a (j 1)*t (j 0)
  rfl

theorem normalPairDirection_tangent (a : Vec k n) (j : Fin 2 → Fin n) :
    a ⬝ᵥ normalPairDirection a j=0 := by
  rw [normalPairDirection,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_single_one,dotProduct_single_one]
  change _*_ - _*_=0
  ring

private theorem tupleDifferences_height {K ι κ : Type} [Field K] [NumberField K] [Finite ι] [Finite κ]
    (x : κ → K) (p q : ι → κ) : mulHeight (fun i ↦ x (p i)-x (q i))≤2^finrank ℚ K*mulHeight x := by
  by_cases zero : x=0
  · subst x
    simpa using (one_le_pow₀ (by norm_num : 1≤(2:ℝ)) : 1≤(2:ℝ)^finrank ℚ K)
  rw [←NumberField.totalWeight_eq_finrank]
  apply height_of_placeBounds _ zero (by norm_num)
  · intro v i
    exact binaryChart_subBound v (by norm_num) (Or.inr le_rfl) _ _ (Finite.le_ciSup (fun a ↦ v (x a)) (p i))
      (Finite.le_ciSup (fun a ↦ v (x a)) (q i))
  · intro v hn i
    simpa only [one_mul] using binaryChart_subBound v le_rfl (Or.inl hn) _ _
      (Finite.le_ciSup (fun a ↦ v (x a)) (p i)) (Finite.le_ciSup (fun a ↦ v (x a)) (q i))

/-- All alternating pairs of original axes use the same coefficient
and normal tuples, over every fixed number field. -/
theorem hyperplaneHessianSamples_height (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ), ∀ (F : Poly K n) (a : Vec K n), F.IsHomogeneous 3 → a≠0 →
      mulHeight (fun t : (Fin 2 → Fin n) × Fin n × Fin n ↦
        hessian F (normalPairDirection a t.1) t.2.1 t.2.2) ≤ C*mulHeight a*coeffHeight F := by
  classical
  let I := Fin n × Fin n × Fin n
  obtain ⟨c,hc,price⟩ := rationalHessianSamples_height (fun i : I ↦ Pi.single i.1 (1:ℚ))
    (fun i ↦ i.2.1) (fun i ↦ i.2.2)
  let d := finrank ℚ K
  have h2 : 1≤(2:ℝ)^d := one_le_pow₀ (by norm_num)
  refine ⟨2^d*c^d,one_le_mul_of_one_le_of_one_le h2 (one_le_pow₀ hc),?_⟩
  intro F a hom na
  let h (i : I) := hessian F (Pi.single i.1 1) i.2.1 i.2.2
  let z (i : Fin n × I) := a i.1*h i.2
  let p (t : (Fin 2 → Fin n) × Fin n × Fin n) : Fin n × I := (t.1 0,t.1 1,t.2)
  let q (t : (Fin 2 → Fin n) × Fin n × Fin n) : Fin n × I := (t.1 1,t.1 0,t.2)
  have samples (t : (Fin 2 → Fin n) × Fin n × Fin n) :
      hessian F (normalPairDirection a t.1) t.2.1 t.2.2=z (p t)-z (q t) := by
    simp only [normalPairDirection,←cubicHessianMap_apply hom,map_sub,map_smul,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,z,p,q,h]
  have tensor : mulHeight z≤mulHeight a*mulHeight h := by
    by_cases zero : h=0
    · simpa [z,zero] using one_le_mulHeight a
    exact (mulHeight_fun_mul_eq na zero).le
  have hess : mulHeight h≤c^d*coeffHeight F := by
    simpa only [h,d,map_coordinateAxis] using price K F hom.totalDegree_le
  rw [funext samples]
  calc
    _ ≤ 2^d*mulHeight z := tupleDifferences_height z p q
    _ ≤ 2^d*(mulHeight a*(c^d*coeffHeight F)) := mul_le_mul_of_nonneg_left
      (tensor.trans (mul_le_mul_of_nonneg_left hess (mulHeight_pos _).le)) (zero_le_one.trans h2)
    _ = _ := by ring

end DimensionGrowth
