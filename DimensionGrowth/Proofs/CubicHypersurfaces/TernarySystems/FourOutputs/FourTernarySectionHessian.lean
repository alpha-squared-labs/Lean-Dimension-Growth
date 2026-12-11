/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryJacobian
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import Mathlib.Algebra.MvPolynomial.Funext

/-! The cross block of an original cubic with four independent
ternary outputs. At a normal parameter with a rank-three Jacobian,
one nonzero output solves for a coefficient coordinate on the cubic.
The coefficient directions are totally isotropic, so this cross
block contributes at least six to the Hessian rank at that point. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n t f : ℕ}

/-- Along a free direction the first polar is the corresponding linear
combination of the normal outputs, pulled back to the original space. -/
theorem normalModel_freePolar [Infinite k] {F : Poly k n} (M : NormalForms k t f)
    (L : Vec k n →ₗ[k] Vec k f × Vec k t)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (u : Vec k n) (free : (L u).2=0) :
    polar F u=linearPullback ((LinearMap.snd k (Vec k f) (Vec k t)).comp L)
      (∑ i,(L u).1 i • M.outputs i) := by
  classical
  apply MvPolynomial.funext
  intro x
  rw [eval_linearPullback]
  change eval x (polar F u)=eval (L x).2 (∑ i,(L u).1 i • M.outputs i)
  let c := eval x F
  let d := dot (L u).1 (M.mapValue (L x).2)
  have sum : eval (L x).2 (∑ i,(L u).1 i • M.outputs i)=d := by
    simp [dot,NormalForms.mapValue,d,smul_eq_C_mul]
  obtain ⟨p,ev,slope⟩ := affineLine_polar_evaluation F x u
  have eq : p=Polynomial.C c+Polynomial.X*Polynomial.C d := by
    apply Polynomial.funext
    intro s
    rw [ev,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,values]
    simp only [map_add,map_smul,Prod.fst_add,Prod.snd_add]
    change ((L x).1+s • (L u).1) ⬝ᵥ M.mapValue ((L x).2+s • (L u).2)+
      eval ((L x).2+s • (L u).2) M.residual = eval x F+s*d
    rw [free,smul_zero,add_zero]
    rw [values,add_dotProduct,smul_dotProduct,smul_eq_mul]
    change _=((L x).1 ⬝ᵥ M.mapValue (L x).2+eval (L x).2 M.residual)+
      s*((L u).1 ⬝ᵥ M.mapValue (L x).2)
    ac_rfl
  rw [sum]
  simpa [eq] using (slope 0).symm

/-- The mixed Hessian pairing on any free vector is the first normal
polar of the associated combination of output quadrics. -/
theorem normalModel_mixedPair [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3) (M : NormalForms k t f)
    (L : Vec k n →ₗ[k] Vec k f × Vec k t)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (x u v : Vec k n) (free : (L u).2=0) :
    dot v (hessian F x *ᵥ u)=eval (L x).2 (polar (∑ i,(L u).1 i • M.outputs i) (L v).2) := by
  change v ⬝ᵥ hessian F x *ᵥ u=_
  rw [←secondPolarValue hom x v u,normalModel_freePolar M L values u free,polar_linearPullback,eval_linearPullback]
  rfl

/-- The selected Jacobian rows occur as mixed Hessian columns at a
point on the original cubic. The free directions are the kernel of
the normal projection belonging to the given presentation. -/
theorem normalModel_mixedHessian_atNormal [IsAlgClosed k] [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (M : NormalForms k t f) (L : Vec k n →ₗ[k] Vec k f × Vec k t)
    (onto : Function.Surjective L)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    {s : ℕ} (e : Fin s → Fin f) (j : Fin s) (z : Vec k t) (nonzero : eval z (M.outputs (e j))≠0) :
    ∃ x,(L x).2=z ∧ eval x F=0 ∧ (jacobian (M.outputs ∘ e) z).rank≤finrank k
      (((LinearMap.snd k (Vec k f) (Vec k t)).comp L).ker.map (hessian F x).mulVecLin) ∧
      2*(jacobian (M.outputs ∘ e) z).rank≤(hessian F x).rank := by
  classical
  let Q := M.outputs ∘ e
  let T := (LinearMap.snd k (Vec k f) (Vec k t)).comp L
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have inv (y) : L (R y)=y := DFunLike.congr_fun right y
  let a := (-eval z M.residual/eval z (Q j)) • (Pi.single (e j) 1 : Vec k f)
  let x := R (a,z)
  have tx : T x=z := congrArg Prod.snd (inv (a,z))
  have on : eval x F=0 := by
    rw [values,show L x=(a,z) from inv _]
    change ((-eval z M.residual/eval z (Q j)) • (Pi.single (e j) 1 : Vec k f)) ⬝ᵥ M.mapValue z+eval z M.residual=0
    rw [smul_dotProduct,single_one_dotProduct,smul_eq_mul]
    change -eval z M.residual/eval z (Q j)*eval z (Q j)+_=0
    rw [div_mul_cancel₀ _ (show eval z (Q j)≠0 from nonzero),neg_add_cancel]
  let H := hessian F x
  let U := T.ker
  let B (u : Vec k n) := ∑ i,(L u).1 i • M.outputs i
  have pair (u : Vec k n) (hu : u∈U) (v : Vec k n) :
      dot v (H *ᵥ u)=dot (T v) (gradientAt (B u) z) := by
    have mixed := normalModel_mixedPair hom M L values x u v (show (L u).2=0 from hu)
    rwa [show (L x).2=z from tx,eval_polar_eq_dot_gradient] at mixed
  have rad : restrictedMatrixRadical H U=U := le_antisymm inf_le_left (fun u hu ↦
    (mem_restrictedMatrixRadical H U u).mpr ⟨hu,fun v hv ↦ (pair u hu v).trans
      (by rw [show T v=0 from hv]; exact zero_dotProduct _)⟩)
  let w (i : Fin s) := R ((Pi.single (e i) 1 : Vec k f),0)
  have free (i) : w i∈U := congrArg Prod.snd (inv _)
  let v (j : Fin t) := R ((0 : Vec k f),Pi.single j 1)
  let read := LinearMap.pi fun j ↦ dotProductEquiv k (Fin n) (v j)
  have column (i : Fin s) : read (H *ᵥ w i)=(jacobian Q z).row i := by
    funext j
    have out : B (w i)=Q i := by
      simp [B,w,inv,Q,Pi.single_apply,ite_smul]
    change dot (v j) (H *ᵥ w i)=_
    rw [pair _ (free i),out,show T (v j)=Pi.single j 1 from congrArg Prod.snd (inv _)]
    exact single_one_dotProduct _ _
  have incl : Submodule.span k (Set.range (jacobian Q z).row)≤(U.map H.mulVecLin).map read := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Submodule.mem_map_of_mem (free i),column i⟩
  have rank := (Submodule.finrank_mono incl).trans (Submodule.finrank_map_le ..)
  rw [(jacobian Q z).finrank_span_range_row] at rank
  have lower := restrictedMatrix_rank_lower H (hessian_isSymm F x) U
  change finrank k U-finrank k (restrictedMatrixRadical H U)+2*finrank k ((restrictedMatrixRadical H U).map H.mulVecLin)≤H.rank at lower
  rw [rad,Nat.sub_self,zero_add] at lower
  exact ⟨x,tx,on,rank,(Nat.mul_le_mul_left 2 rank).trans lower⟩

/-- The mixed column bound at a zero, with the unmarked normal coordinate
interface used by the original cubic section estimates. -/
theorem normalModel_mixedHessian_of_jacobian [IsAlgClosed k] [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (M : NormalForms k t f) (L : Vec k n →ₗ[k] Vec k f × Vec k t)
    (onto : Function.Surjective L)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    {s : ℕ} (e : Fin s → Fin f) (j : Fin s) (z : Vec k t) (nonzero : eval z (M.outputs (e j))≠0) :
    ∃ x,eval x F=0 ∧ (jacobian (M.outputs ∘ e) z).rank≤finrank k
      (((LinearMap.snd k (Vec k f) (Vec k t)).comp L).ker.map (hessian F x).mulVecLin) ∧
      2*(jacobian (M.outputs ∘ e) z).rank≤(hessian F x).rank := by
  obtain ⟨x,_,zero,mixed,bound⟩ := normalModel_mixedHessian_atNormal hom M L onto values e j z nonzero
  exact ⟨x,zero,mixed,bound⟩

/-- At any normal parameter where one selected output is nonzero,
the original cubic has a point whose Hessian rank is at least twice
the Jacobian rank of the selected outputs. -/
theorem normalModel_sectionHessian_of_jacobian [IsAlgClosed k] [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (M : NormalForms k t f) (model : M.hasModel F)
    {s : ℕ} (e : Fin s → Fin f) (j : Fin s) (z : Vec k t) (nonzero : eval z (M.outputs (e j))≠0) :
    ∃ x,eval x F=0 ∧ 2*(jacobian (M.outputs ∘ e) z).rank≤(hessian F x).rank := by
  obtain ⟨L,onto,values⟩ := model
  obtain ⟨x,on,_,rank⟩ := normalModel_mixedHessian_of_jacobian hom M L onto values e j z nonzero
  exact ⟨x,on,rank⟩

/-- A cubic with at least four independent ternary outputs has a
rank-six or higher Hessian at an actual zero in its original space.
Extra vertex coordinates in the presentation are allowed. -/
theorem fourTernaryModel_sectionHessian [IsAlgClosed k] [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (M : NormalForms k 3 f) (large : 4≤f) (model : M.hasModel F) :
    ∃ x,eval x F=0 ∧ 6≤(hessian F x).rank := by
  let e := Fin.castLE large
  obtain ⟨z,nonzero,full⟩ := fourTernary_fullJacobian (M.outputs ∘ e) (fun i ↦ M.quadratic (e i))
    (M.independent.comp e (Fin.castLE_injective large)) 0
  obtain ⟨x,on,rank⟩ := normalModel_sectionHessian_of_jacobian hom M model e 0 z nonzero
  exact ⟨x,on,by omega⟩

end DimensionGrowth
