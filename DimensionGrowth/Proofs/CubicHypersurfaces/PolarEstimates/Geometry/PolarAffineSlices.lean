/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSlices
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositePrincipalSlices

/-! The affine equations on a fixed coordinate section of the translated
cubic. Their highest parts are independent of the frozen coordinates. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

private theorem homogeneous_freezeTrailing_zero {k : Type} [Field k] {m s d : ℕ}
    {P : Poly k (m+s)} (hom : P.IsHomogeneous d) :
    (freezeTrailing (0:Vec k s) P).IsHomogeneous d := by
  let v := Fin.append (X : Fin m → Poly k m) (fun _ : Fin s ↦ C (0:k))
  have linear (i) : (v i).IsHomogeneous 1 := by
    cases i using Fin.addCases with
    | left i => simpa only [v,Fin.append_left] using isHomogeneous_X k i
    | right i => simp [v,isHomogeneous_zero,-Fin.natAdd_eq_addNat]
  change (aeval (R:=k) v P).IsHomogeneous d
  simpa only [one_mul] using hom.aeval v linear

/-- For every offset, the two original endpoint equations are f and
f+q. The geometric leading quadric is the restriction of the polar at
the actual displacement; the leading cubic is the unshifted restriction. -/
theorem polarSlice_parallelEquations {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]
    {m s : ℕ} (F : Poly k (m+s)) (hom : F.IsHomogeneous 3) (h : Vec k (m+s))
    (hf : freezeTrailing (0:Vec k s) F ≠ 0)
    (hq : freezeTrailing (0:Vec k s) (polar F h) ≠ 0) (z : Vec k s) :
    ∃ q f : Poly k m, q.totalDegree=2 ∧ f.totalDegree=3 ∧
      atInfinity q=geometric (freezeTrailing (0:Vec k s) (polar F h)) ∧
      atInfinity f=geometric (freezeTrailing (0:Vec k s) F) ∧
      ∀ x : Vec k m, eval x f=eval (Fin.append x z) F ∧ eval x (f+q)=eval (Fin.append x z+h) F := by
  let p (i : Fin m) := i.castAdd s
  let A := (hessian F h).submatrix p p
  let T := freezeTrailing (0:Vec k s) (polar F h)
  have homogeneous : T.IsHomogeneous 2 := homogeneous_freezeTrailing_zero (cubicPolar_homogeneous hom h)
  have matrix (x : Vec k m) : (2:k)⁻¹ * quad A x = eval x T := by
    let y := Fin.append x (0:Vec k s)
    have block : quad (hessian F h) y=quad A x := by
      simp [quad,dot,Matrix.mulVec,dotProduct,y,A,p,Fin.sum_univ_add,-Fin.natAdd_eq_addNat]
    have eq : quad (hessian F h) y=2*eval y (polar F h) := by
      rw [←cubicHessianMap_apply hom]
      exact (quadricHessian_spec (cubicPolar_homogeneous hom h)).2.2 y
    rw [←block,eq,←mul_assoc,inv_mul_cancel₀ (NeZero.ne (2:k)),one_mul,eval_freezeTrailing]
  obtain ⟨l,c,fibre⟩ := oppositeDifference_principalSlice F hom h (Equiv.refl (Fin (m+s))) z
  let P := linForm l+C c
  have linear : (linForm l).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ ↦ (isHomogeneous_X k i).C_mul _)
  have degP : P.totalDegree < 2 := (totalDegree_add ..).trans_lt
    (max_lt (linear.totalDegree_le.trans_lt (by decide)) (by simp))
  have degree : T.totalDegree=2 := homogeneous.totalDegree hq
  have degreeQ : (T+P).totalDegree=2 :=
    (totalDegree_add_eq_left_of_totalDegree_lt (degP.trans_eq degree.symm)).trans degree
  obtain ⟨degF,leadF⟩ := cubicSlice_atInfinity F hom hf z
  refine ⟨T+P,freezeTrailing z F,degreeQ,degF,?_,leadF,?_⟩
  · simp only [atInfinity,degreeQ,map_add,homogeneousComponent_eq_self homogeneous,
      homogeneousComponent_eq_zero 2 _ degP,add_zero,T]
  · intro x
    refine ⟨eval_freezeTrailing ..,?_⟩
    have eq : eval (Fin.append x z+h) F - eval (Fin.append x z) F = (2:k)⁻¹*quad A x+dot l x+c := by
      simpa [A,p,Function.comp_def] using fibre x
    have value : eval x (linForm l)=dot l x := by simp [linForm,dot]
    rw [matrix] at eq
    simp only [map_add,eval_freezeTrailing,P,value,eval_C]
    linear_combination -eq

end DimensionGrowth
