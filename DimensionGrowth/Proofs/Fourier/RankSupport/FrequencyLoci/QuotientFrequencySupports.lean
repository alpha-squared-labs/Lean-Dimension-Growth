/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
public import DimensionGrowth.Statements.Analytic

/-! Geometric displacement--frequency supports after lifting a
quotient row. The displacement fibre has its actual kernel dimension.
The frequency, in contrast, is the image of the quotient covector. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A quotient row in 2m parameters of codimension j lifts to codimension
j+(n-m) in 2n parameters. A single linear parametrization, chosen over
the ground field, works simultaneously for every geometric stratum. -/
theorem quotientFrequency_geometricSupports (m n b : ℕ) :
    ∃ d, ∀ (k : Type) [Field k] (L : Vec k n →ₗ[k] Vec k m) (R D : Vec k m →ₗ[k] Vec k n),
      (∀ y, L (R y)=y) → ∃ lift : Set (Vec (Alg k) (m+m)) → Set (Vec (Alg k) (n+n)),
        (∀ S j, complexity S b → codimAtLeast S j → complexity (lift S) d ∧ codimAtLeast (lift S) (j+(n-m))) ∧
        ∀ S (h : Vec k n) (v : Vec k m), geomGrid S (Fin.append (L h) v) → geomGrid (lift S) (Fin.append h (D v)) := by
  let r := n-m
  obtain ⟨d,images⟩ := parametrizedImage_complexity (m+m) r (n+n) b 1
  refine ⟨d,?_⟩
  intro k _ L R D split
  have onto : Function.Surjective L := fun y ↦ ⟨R y,split y⟩
  have total := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have rk : finrank k L.ker=r := by dsimp only [r]; omega
  let B := (finBasisOfFinrankEq k L.ker rk).equivFun
  let V := L.ker.subtype.comp B.symm.toLinearMap
  let label : Vec k ((m+m)+r) →ₗ[k] Vec k m := LinearMap.funLeft k k (fun i ↦ (i.castAdd m).castAdd r)
  let freq : Vec k ((m+m)+r) →ₗ[k] Vec k m := LinearMap.funLeft k k (fun i ↦ (i.natAdd m).castAdd r)
  let tail : Vec k ((m+m)+r) →ₗ[k] Vec k r := LinearMap.funLeft k k (Fin.natAdd (m+m))
  let move := R.comp label + V.comp tail
  let dual := D.comp freq
  let u : Fin (n+n) → Poly k ((m+m)+r) := Fin.append (fun i ↦ linearPullback move (X i)) (fun i ↦ linearPullback dual (X i))
  let ι := algebraMap k (Alg k)
  let F (i) := MvPolynomial.map ι (u i)
  have degree (i) : (F i).totalDegree ≤ 1 := by
    cases i using Fin.addCases with
    | left i =>
      rw [show F (i.castAdd n)=MvPolynomial.map ι (linearPullback move (X i)) by simp [F,u]]
      exact ((homogeneous_linearPullback move (isHomogeneous_X k i)).map ι).totalDegree_le
    | right i =>
      rw [show F (i.natAdd n)=MvPolynomial.map ι (linearPullback dual (X i)) by simp [F,u,-Fin.natAdd_eq_addNat]]
      exact ((homogeneous_linearPullback dual (isHomogeneous_X k i)).map ι).totalDegree_le
  refine ⟨fun S ↦ parametrizedImage S F,?_,?_⟩
  · intro S j cS dS
    refine ⟨images (Alg k) S F cS degree,?_⟩
    rcases dS with rfl | ⟨le,dim⟩
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun _ ⟨_,hx,_⟩ ↦ hx))
    have add : r+m=n := by omega
    have eq : (m+m-j)+r=(n+n)-(j+(n-m)) := by dsimp only [r] at *; omega
    refine Or.inr ⟨by omega,?_⟩
    calc
      _ ≤ affineDim S+r := parametrizedImage_dimension S F
      _ ≤ ((m+m-j:ℕ):WithBot ℕ∞)+r := add_le_add dim le_rfl
      _ = _ := by rw [←Nat.cast_add,eq]
  · intro S h v mem
    let w : L.ker := ⟨h-R (L h),by rw [LinearMap.mem_ker,map_sub,split,sub_self]⟩
    let z := Fin.append (L h) v
    let t := B w
    let x := Fin.append z t
    have head : label x=L h := funext fun i ↦ by simp [label,x,z,LinearMap.funLeft]
    have mid : freq x=v := funext fun i ↦ by simp [freq,x,z,LinearMap.funLeft,-Fin.natAdd_eq_addNat]
    have last : tail x=t := funext fun i ↦ Fin.append_right ..
    have first : move x=h := by
      change R (label x)+(B.symm (tail x)).val=h
      rw [head,last,show B.symm t=w from B.symm_apply_apply w]
      change R (L h)+(h-R (L h))=h
      abel
    have value (i) : eval x (u i)=Fin.append h (D v) i := by
      cases i using Fin.addCases with
      | left i => simp [u,eval_linearPullback,first]
      | right i => simp [u,eval_linearPullback,dual,mid,-Fin.natAdd_eq_addNat]
    refine ⟨extendVec ι z,mem,extendVec ι t,funext fun i ↦ ?_⟩
    change eval (Fin.append (extendVec ι z) (extendVec ι t)) (MvPolynomial.map ι (u i))=ι _
    have eq : Fin.append (extendVec ι z) (extendVec ι t)=ι ∘ x := by
      funext j
      cases j using Fin.addCases <;> simp [extendVec,x,-Fin.natAdd_eq_addNat]
    rw [eq,←MvPolynomial.map_eval,value]

end DimensionGrowth
