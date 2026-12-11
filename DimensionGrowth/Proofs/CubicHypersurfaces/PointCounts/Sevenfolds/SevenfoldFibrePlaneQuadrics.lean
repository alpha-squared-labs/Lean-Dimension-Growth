/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSkewFibreLines
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import Mathlib.Algebra.MvPolynomial.Funext

/-! A plane through one fibre line and a point on a skew fibre line
dominates the normal image. On that plane the quadrics are linear
combinations of a binary quadratic and the three multiples of the
line equation. Their image is consequently a quadric surface. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {f n : ℕ} {M : NormalForms k 4 f}

private def fibrePlane (l : NormalFibreLine M) (y : Vec k 4) : Vec k 3 →ₗ[k] Vec k 4 :=
  Fintype.linearCombination k ![l.point,l.direction,y]

private theorem fibrePlane_apply (l : NormalFibreLine M) (y : Vec k 4) (x : Vec k 3) :
    fibrePlane l y x=x 0 • l.point+x 1 • l.direction+x 2 • y := by
  simp [fibrePlane,Fintype.linearCombination_apply,Fin.sum_univ_three,add_assoc]

private theorem fibreLine_zeroCoordinates (l : NormalFibreLine M) (a b : k)
    (eq : a • l.point+b • l.direction=0) : a=0 ∧ b=0 := by
  have z : b=0 := by
    by_contra nb
    have mem : b • l.direction∈k ∙ l.point := by
      rw [eq_neg_of_add_eq_zero_right eq]
      exact (k ∙ l.point).neg_mem ((k ∙ l.point).smul_mem a (Submodule.mem_span_singleton_self _))
    exact l.independent (by simpa only [inv_smul_smul₀ nb] using (k ∙ l.point).smul_mem b⁻¹ mem)
  rw [z,zero_smul,add_zero] at eq
  exact ⟨(smul_eq_zero.mp eq).resolve_right l.point_ne,z⟩

private theorem fibrePlane_fullRank [CharZero k] (l m : NormalFibreLine M) (skew : Disjoint l.space m.space) :
    3≤(jacobian (fun i ↦ linearPullback (fibrePlane l m.point) (M.outputs i)) ![0,0,1]).rank := by
  let E := fibrePlane l m.point
  let J := (jacobian M.outputs m.point).mulVecLin
  have inj : Function.Injective (J.comp E) := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x zero
    have inside : E x∈k ∙ m.direction := m.kernel ▸ (show E x∈J.ker from zero)
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp inside
    rw [fibrePlane_apply] at eq
    let u := x 0 • l.point+x 1 • l.direction
    have inL : u∈l.space := Submodule.add_mem_sup
      (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩) (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
    have difference : u=a • m.direction-x 2 • m.point := by rw [eq,add_sub_cancel_right]
    have inM : u∈m.space := difference ▸ m.space.sub_mem
      (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
      (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩))
    have z : u=0 := (Submodule.disjoint_def.mp skew) u inL inM
    obtain ⟨x₀,x₁⟩ := fibreLine_zeroCoordinates l _ _ z
    have rel : x 2 • m.point+(-a) • m.direction=0 := by rw [neg_smul,←sub_eq_add_neg,eq,x₀,x₁]; simp
    have x₂ := (fibreLine_zeroCoordinates m _ _ rel).1
    funext i; fin_cases i <;> assumption))
  let q := fun i ↦ linearPullback E (M.outputs i)
  let t : Vec k 3 := ![0,0,1]
  have et : E t=m.point := by simp [E,t,fibrePlane_apply]
  have jac : jacobian q t=jacobian M.outputs m.point*E.toMatrix' := by
    rw [←et]
    ext i j
    exact gradientAt_linearPullback E (M.outputs i) t j
  change 3≤(jacobian q t).rank
  rw [jac,←Matrix.finrank_range_mulVecLin,Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix']
  exact (LinearMap.finrank_range_of_inj inj |>.trans (finrank_fin_fun k)).ge

@[expose] def normalFibreQuadric (d : k) : Poly k 4 := X 0*X 3-X 1^2-C d*X 2^2

theorem normalFibreQuadric_homogeneous (d : k) : (normalFibreQuadric d).IsHomogeneous 2 :=
  (((isHomogeneous_X k 0).mul (isHomogeneous_X k 3)).sub ((isHomogeneous_X k 1).pow 2)).sub
    (((isHomogeneous_X k 2).pow 2).C_mul _)

private def fibrePlanePolynomials (d : k) : Fin 4 → Poly k 3 :=
  ![X 0^2+C d*X 1^2,X 0*X 2,X 1*X 2,X 2^2]

private theorem fibrePlane_forms [CharZero k] (l : NormalFibreLine M) (y : Vec k 4) :
    ∃ A : Matrix (Fin f) (Fin 4) k,∀ i,
      linearPullback (fibrePlane l y) (M.outputs i)=Fintype.linearCombination k (fibrePlanePolynomials l.coefficient) (A i) := by
  let v (i : Fin f) := (quadricHessian k 4 (M.outputs i))*ᵥ y
  let A : Matrix (Fin f) (Fin 4) k := fun i ↦
    ![M.mapValue l.point i,v i ⬝ᵥ l.point,v i ⬝ᵥ l.direction,M.mapValue y i]
  refine ⟨A,fun i ↦ MvPolynomial.funext (fun x ↦ ?_)⟩
  rw [eval_linearPullback,fibrePlane_apply,quadric_normalIncrement (M.quadratic i),Matrix.mulVec_smul,
    smul_dotProduct,dotProduct_add,dotProduct_smul,dotProduct_smul,(M.quadratic i).eval_smul]
  have binary := congrFun (l.values (x 0) (x 1)) i
  change eval _ (M.outputs i)=(x 0^2+l.coefficient*x 1^2)*M.mapValue l.point i at binary
  rw [binary]
  simp [A,v,Fintype.linearCombination_apply,Fin.sum_univ_four,fibrePlanePolynomials,smul_eq_C_mul,NormalForms.mapValue]
  ring

/-- Two skew normal fibre lines force exactly four outputs and a
nonzero quadratic equation on the original image. -/
theorem quaternaryNormal_quadricCoordinates [CharZero k] (M : NormalForms k 4 f)
    (many : 4≤f) (upper : ∀ z,(jacobian M.outputs z).rank≤3)
    (l m : NormalFibreLine M) (skew : Disjoint l.space m.space) :
    f=4 ∧ ∃ T : Vec k f ≃ₗ[k] Vec k 4,aeval M.outputs (linearPullback T.toLinearMap (normalFibreQuadric l.coefficient))=0 := by
  let E := fibrePlane l m.point
  let Q (i : Fin f) := linearPullback E (M.outputs i)
  obtain ⟨_,ind,transfer⟩ := quaternaryNormal_fullRankPlane M upper E ![0,0,1] (fibrePlane_fullRank l m skew)
  obtain ⟨A,entries⟩ := fibrePlane_forms l m.point
  let V := fibrePlanePolynomials l.coefficient
  have row : LinearIndependent k A.row := by
    apply LinearIndependent.of_comp (Fintype.linearCombination k V)
    have comp : Fintype.linearCombination k V ∘ A.row=Q := funext fun i ↦ (entries i).symm
    rw [comp]
    exact ind
  have small : f≤4 := by simpa only [Fintype.card_fin,finrank_fin_fun] using row.fintype_card_le_finrank
  have four : f=4 := by omega
  subst f
  refine ⟨rfl,?_⟩
  have unit := Matrix.linearIndependent_row_iff_isUnit.mp row
  let e := LinearEquiv.ofBijective A.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr unit,Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩
  let R := normalFibreQuadric l.coefficient
  let P := linearPullback e.symm.toLinearMap R
  refine ⟨e.symm,(transfer P).mp ?_⟩
  apply MvPolynomial.funext
  intro x
  change aeval (R:=k) x (aeval Q P)=_
  rw [comp_aeval_apply]
  have formulas : (fun i ↦ eval x (Q i))=e (fun h ↦ eval x (V h)) := by
    funext i
    change eval x (Q i)=∑ h,A i h*eval x (V h)
    rw [show Q i=Fintype.linearCombination k V (A i) from entries i]
    simp only [Fintype.linearCombination_apply,map_sum,smul_eq_C_mul,map_mul,eval_C]
  change eval (fun i ↦ eval x (Q i)) P=eval x 0
  rw [formulas,eval_linearPullback,LinearEquiv.coe_toLinearMap,e.symm_apply_apply,map_zero]
  simp [R,normalFibreQuadric,V,fibrePlanePolynomials]
  ring

/-- Every essential quaternary output system of a small-Gauss cubic
has a quadric image. The original-field construction only uses that
the characteristic is zero. -/
theorem quaternaryNormal_quadricImage [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k 4 f) (model : M.hasModel F)
    (many : 4≤f) (upper : ∀ z,(jacobian M.outputs z).rank≤3)
    (essential : ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0)
    (primitive : ∀ D,(∀ i,D∣M.outputs i) → IsUnit D) :
    f=4 ∧ ∃ P : Poly k f,P≠0 ∧ P.IsHomogeneous 2 ∧ aeval M.outputs P=0 := by
  obtain ⟨l,m,skew⟩ := quaternaryNormal_skewFibreLines hom on M model many upper essential primitive
  obtain ⟨four,T,zero⟩ := quaternaryNormal_quadricCoordinates M many upper l m skew
  let P := linearPullback T.toLinearMap (normalFibreQuadric l.coefficient)
  refine ⟨four,P,?_,homogeneous_linearPullback _ (normalFibreQuadric_homogeneous _),zero⟩
  intro vanish
  let test : Vec k 4 := ![1,0,0,1]
  have value := congrArg (eval (T.symm test)) vanish
  rw [eval_linearPullback,LinearEquiv.coe_toLinearMap,T.apply_symm_apply,map_zero] at value
  simp [normalFibreQuadric,test] at value

end DimensionGrowth
