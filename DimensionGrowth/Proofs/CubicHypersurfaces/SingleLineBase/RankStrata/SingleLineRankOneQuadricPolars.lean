/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourCriticalDirections
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourCriticalDirections
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts

/-! Opposite scalars on the rank-one quadric surface of the single-line count with surface image.
The normal coordinates are ordered as (y,x,z,w). -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineRankOneQuadric
variable {k : Type} [Field k]

def output (p : Vec k 4) : Vec k 4 := ![p 0^2,p 1^2,p 1*p 0,p 1*p 2]

def forms (k : Type) [Field k] : Fin 4 → Poly k 4 :=
  ![X 0 ^ 2, X 1 ^ 2, X 1 * X 0, X 1 * X 2]

theorem eval_forms (t : Vec k 4) (i : Fin 4) : eval t (forms k i) = output t i := by
  fin_cases i <;> simp [forms,output]

def normal (C : Poly k 4) (hom : C.IsHomogeneous 3) : NormalForms k 4 4 where
  outputs := forms k
  quadratic i := by
    fin_cases i <;> first | exact isHomogeneous_X_pow _ _ | exact (isHomogeneous_X ..).mul (isHomogeneous_X ..)
  independent := by
    refine Fintype.linearIndependent_iff.mpr fun c rel i ↦ ?_
    have atPoint (x : Vec k 4) : ∑ j,c j*output x j=0 := by
      simpa only [smul_eq_C_mul,map_sum,map_mul,eval_C,eval_forms,map_zero] using congrArg (eval x) rel
    have first : c 0=0 := by simpa [output,Fin.sum_univ_four] using atPoint ![1,0,0,0]
    have second : c 1=0 := by simpa [output,Fin.sum_univ_four] using atPoint ![0,1,0,0]
    fin_cases i
    · exact first
    · exact second
    · simpa [output,Fin.sum_univ_four,first,second] using atPoint ![1,1,0,0]
    · simpa [output,Fin.sum_univ_four,second] using atPoint ![0,1,1,0]
  residual := C
  cubic := hom

theorem normal_value (C : Poly k 4) (hom : C.IsHomogeneous 3) (x : Vec k 4) :
    (normal C hom).mapValue x = output x := funext (eval_forms x)

theorem jacobian_eq (p : Vec k 4) : jacobian (forms k) p =
    !![2*p 0,0,0,0; 0,2*p 1,0,0; p 1,p 0,0,0; 0,p 2,p 1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian,forms,Derivation.leibniz,pderiv_X,smul_eq_mul]

theorem rank_three_of_x [NeZero (2:k)] (p : Vec k 4) (ny : p 1 ≠ 0) :
    3 ≤ (jacobian (forms k) p).rank := by
  let J := jacobian (forms k) p
  let r : Fin 3 → Fin 4 := ![1,2,3]
  let s : Fin 3 → Fin 4 := ![1,0,2]
  have unit : (J.submatrix r s).det≠0 := by
    rw [det_fin_three]
    simp [J,r,s,jacobian_eq,submatrix_apply,ny,NeZero.ne (2:k)]
  simpa only [rank_of_det_ne_zero unit,Fintype.card_fin] using J.rank_submatrix_le r s

theorem rank_two_of_y [NeZero (2:k)] (p : Vec k 4) (nx : p 0 ≠ 0) :
    2 ≤ (jacobian (forms k) p).rank := by
  let J := jacobian (forms k) p
  let s : Fin 2 → Fin 4 := ![0,1]
  let r : Fin 2 → Fin 4 := ![0,2]
  have unit : (J.submatrix r s).det ≠ 0 := by
    rw [det_fin_two]
    simp [J,r,s,jacobian_eq,submatrix_apply,nx,NeZero.ne (2:k)]
  simpa only [rank_of_det_ne_zero unit,Fintype.card_fin] using J.rank_submatrix_le r s

/-- The general base point determines its normal hyperplane intrinsically
as the kernel of the actual differential. -/
theorem base_kernel (p : Vec k 4) (hx : p 0=0) (hy : p 1=0) (tail : p 2≠0) :
    jacobian (forms k) p ≠ 0 ∧ ∀ t, t ∈ (jacobian (forms k) p).mulVecLin.ker ↔ t 1=0 := by
  constructor
  · intro zero
    exact tail (by simpa [jacobian_eq] using congrArg (fun J : Mat k 4 ↦ J 3 1) zero)
  intro t
  change (jacobian (forms k) p) *ᵥ t=0 ↔ t 1=0
  rw [jacobian_eq]
  constructor
  · intro zero
    simpa [mulVec,dotProduct,Fin.sum_univ_four,hy,tail] using congrFun zero 3
  · intro zero
    funext i
    fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_four,hx,hy,zero]

section Polar
variable [Infinite k] [NeZero (2:k)] {n : ℕ} {F : Poly k n}
variable (hom : F.IsHomogeneous 3) (C : Poly k 4) (hC : C.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ h, eval h F=dot (e h).1 (output (e h).2)+eval (e h).2 C)
include hom hC form

theorem hessian_bounds (h : Vec k n) :
    ((e h).2 1 ≠ 0 → 6 ≤ (hessian F h).rank) ∧
    ((e h).2 0 ≠ 0 → 4 ≤ (hessian F h).rank) := by
  have mixed := normalModel_displacementCrossRank (normal C hC) F hom e
    (fun x ↦ by rw [normal_value]; exact form x) h
  change 2*(jacobian (forms k) (e h).2).rank ≤ (hessian F h).rank at mixed
  exact ⟨fun ny ↦ (Nat.mul_le_mul_left 2 (rank_three_of_x _ ny)).trans mixed,
    fun nx ↦ (Nat.mul_le_mul_left 2 (rank_two_of_y _ nx)).trans mixed⟩

/-- A polar of rank at most two on the binary displacement axis forces
the derivative of the residual cubic to equal a specified multiple of
the first square everywhere on the endpoint hyperplane. -/
theorem lowHessian_base_restriction (h : Vec k n)
    (hx : (e h).2 0=0) (hy : (e h).2 1=0) (tail : (e h).2 2≠0)
    (low : (hessian F h).rank≤2) (t : Vec k 4) (on : t 1=0) :
    eval t (polar C (e h).2)+(e h).1 0*t 0^2=0 := by
  obtain ⟨nz,ker⟩ := base_kernel (e h).2 hx hy tail
  have van := normalModel_lowHessian_restriction (normal C hC) F hom e
    (fun x ↦ by rw [normal_value]; exact form x) h nz low t ((ker t).mpr on)
  rw [normal_value] at van
  simpa [dot,output,Fin.sum_univ_four,on,normal] using van


end Polar

section Critical
/-- A singular cone of dimension four forces a binary displacement whose
derivative on y=0 is independent of x². Valid also in residue characteristic
greater than three. -/
theorem exists_criticalDirection_test [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (dim : affineDim (singularCone F)=4)
    (G : Poly k 4) (hg : G.IsHomogeneous 3) (e : Vec k 8 ≃ₗ[k] Vec k 4 × Vec k 4)
    (form : ∀ h,eval h F=dot (e h).1 (output (e h).2)+eval (e h).2 G) :
    ∃ u : Vec k 2,¬∃ c : k,∀ t : Vec k 4,t 1=0 → eval t (polar G (ExceptionalFour.binaryTail u))=c*t 0^2 := by
  classical
  by_contra! all
  have base (u) := ExceptionalFour.residualBase hg u (all u).choose_spec
  let E := ExceptionalFour.binaryCoordinates e
  let L := E.toLinearMap.comp (LinearMap.inl k (Vec k 6) (Vec k 2))
  let J := (LinearMap.fst k (Vec k 6) (Vec k 2)).comp E.symm.toLinearMap
  let N := E.toLinearMap.comp (LinearMap.inr k (Vec k 6) (Vec k 2))
  let P (x : Vec k 6) := ExceptionalFour.binaryTail (back (m:=4) x)
  have source (x) : (e (L x)).2=P x := by
    change (e (e.symm _)).2=P x
    rw [e.apply_symm_apply];exact funext fun i ↦ by fin_cases i <;> rfl
  have radical (x) : output (P x)=0 := by funext i;fin_cases i <;> simp [P,ExceptionalFour.binaryTail,output]
  have zero (x) : eval (L x) F=0 := by
    rw [form,source,radical,show dot (e (L x)).1 (0:Vec k 4)=0 from dotProduct_zero _,zero_add]
    exact (base _).1
  let a : Vec k 2 := ![1,0]
  have na : a≠0 := fun eq ↦ one_ne_zero (congrFun eq 0)
  have normalDir : (e (N a)).2=(![1,0,0,0] : Vec k 4) := by
    change (e (e.symm _)).2=_
    rw [e.apply_symm_apply];exact funext fun i ↦ by fin_cases i <;> rfl
  obtain ⟨x,nz⟩ := codimensionTwoSpan_normalPolar hom L J (fun x ↦ by simp [J,L])
    N E (fun x t ↦ by change E (x,t)=E (x,0)+E (0,t);rw [←map_add];simp) zero (d:=4) dim (by decide) a na
  have val (v) : eval v F=dot (e.toLinearMap v).1 ((normal G hg).mapValue (e.toLinearMap v).2)+
      eval (e.toLinearMap v).2 (normal G hg).residual := by rw [normal_value];exact form v
  have polarEq := normalModel_basePolar (normal G hg) e.toLinearMap val (L x) (N a)
    (by rw [normal_value];exact (source x) ▸ radical x)
  have first (i : Fin 4) : eval (P x) (polar (forms k i) ![1,0,0,0])=0 := by
    fin_cases i <;> simp [polar,forms,Fin.sum_univ_four,P,ExceptionalFour.binaryTail,pderiv_X,smul_eq_mul]
  apply nz
  rw [polarEq]
  change (∑ i,(e (L x)).1 i * eval (e (L x)).2 (polar (forms k i) (e (N a)).2))+eval (e (L x)).2 (polar G (e (N a)).2)=0
  simp only [source,normalDir,first,mul_zero,Finset.sum_const_zero,zero_add]
  exact (base _).2


end Critical
end DimensionGrowth.SingleLineRankOneQuadric
