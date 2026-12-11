/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySpecialization
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.Algebra.MvPolynomial.Funext

/-! A flag-preserving change of section allows an arbitrary shear of the
quadratic variables. The shear disappears on the binary slice, on which
both the source and output changes are invertible. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Infinite k] {m : ℕ}

private theorem binarySpan_change (B D : Fin m → Poly k 3) (A : Vec k m ≃ₗ[k] Vec k m)
    (E : Vec k 2 ≃ₗ[k] Vec k 2) (test : ∀ s,
      quadricZeroCentreOutputs D (flagTailLift s)=A.toLinearMap.toMatrix'ᵀ*ᵥ
        quadricZeroCentreOutputs B (flagTailLift (E s))) :
    finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction D)))=
      finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) := by
  let P := Fintype.linearCombination k (quadricZeroCentreRestriction B)
  let Q := Fintype.linearCombination k (quadricZeroCentreRestriction D)
  let V := (linearPullback E.toLinearMap).toLinearMap
  have inj : Function.Injective V := by
    intro f g eq
    apply MvPolynomial.funext
    intro t
    obtain ⟨s,rfl⟩ := E.surjective t
    exact (eval_linearPullback _ _ _).symm.trans ((congrArg (eval s) eq).trans (eval_linearPullback _ _ _))
  have vals (Y : Fin m → Poly k 3) (z s) : eval s (Fintype.linearCombination k (quadricZeroCentreRestriction Y) z)=
      z ⬝ᵥ quadricZeroCentreOutputs Y (flagTailLift s) := by
    simp only [Fintype.linearCombination_apply,quadricZeroCentreRestriction,map_sum,smul_eq_C_mul,map_mul,eval_C,
      eval_linearPullback,dotProduct,quadricZeroCentreOutputs]
  have id (z) : Q z=V (P (A z)) := by
    apply MvPolynomial.funext
    intro s
    rw [show eval s (V (P (A z)))=eval (E s) (P (A z)) from eval_linearPullback ..,show Q=_ from rfl,
      show P=_ from rfl,vals,vals,test,dotProduct_transpose_mulVec,dotProduct_comm,LinearMap.toMatrix'_mulVec]
    rfl
  have range : Q.range=P.range.map V := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨P (A z),⟨A z,rfl⟩,(id z).symm⟩
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩;exact ⟨A.symm z,by rw [id,A.apply_symm_apply]⟩
  rw [←Fintype.range_linearCombination,←Fintype.range_linearCombination]
  change finrank k Q.range=finrank k P.range
  rw [range]
  exact (Submodule.equivMapOfInjective V inj P.range).finrank_eq.symm

/-- In every block-triangular section with a nonzero first normal
multiplier the new equation again has a nonsingular Gram matrix and
at least two independent binary quadratics, over the same field. -/
theorem largeTernary_changeBlocks {F : Poly k (m+3)} (hom : F.IsHomogeneous 3)
    (A : Vec k m ≃ₗ[k] Vec k m) (D : Vec k 3 →ₗ[k] Vec k m) (T : Vec k 3 →ₗ[k] Vec k 3)
    (E : Vec k 2 ≃ₗ[k] Vec k 2) {u : k} (nu : u≠0) (y : ∀ t,T t 0=u*t 0)
    (binary : ∀ s,T (flagTailLift s)=flagTailLift (E s))
    (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0) (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (c : Poly k 3) (rank : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (form : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) (A x+D t) (T t)) :
    ∃ (P : Mat k m) (Q : Fin m → Poly k 3) (g : Poly k 3),P.IsSymm ∧ P.det≠0 ∧
      (∀ i,(Q i).IsHomogeneous 2) ∧ g.IsHomogeneous 3 ∧
      2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction Q))) ∧
      ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel P Q (fun z ↦ eval z g) x t := by
  let S := A.toLinearMap.toMatrix'
  let R := T.toMatrix'
  let V := Sᵀ*M*D.toMatrix'
  let P := u • (Sᵀ*M*S)
  let Q (i) := NormalForms.changedOutput S R B i + (C (2*u)*X (0:Fin 3))*linForm (V.row i)
  let inclusion := (splitEndpointCoordinates k m 3).symm.toLinearMap.comp (LinearMap.inr k (Vec k m) (Vec k 3))
  let g := linearPullback inclusion F
  have good : S.det≠0 := (isUnit_iff_isUnit_det _).mp
    (mulVec_injective_iff_isUnit.mp (by intro v w eq;exact A.injective ((A.toLinearMap.toMatrix'_mulVec v).symm.trans (eq.trans (A.toLinearMap.toMatrix'_mulVec w))))) |>.ne_zero
  have symP : P.IsSymm := by
    apply Matrix.IsSymm.smul
    simp [Matrix.IsSymm,transpose_mul,sym.eq,Matrix.mul_assoc]
  have detP : P.det≠0 := by
    rw [show P=_ from rfl,det_smul,det_mul,det_mul,det_transpose]
    exact mul_ne_zero (pow_ne_zero _ nu) (mul_ne_zero (mul_ne_zero good det) good)
  have qh (i) : (Q i).IsHomogeneous 2 := by
    apply IsHomogeneous.add
    · apply homogeneous_linearPullback
      exact (homogeneousSubmodule (Fin 3) k 2).sum_mem fun j _ ↦ (homogeneousSubmodule (Fin 3) k 2).smul_mem _ (bh j)
    · exact ((isHomogeneous_X k (0:Fin 3)).C_mul (2*u)).mul
        (show (linForm (V.row i)).IsHomogeneous 1 from IsHomogeneous.sum _ _ _ fun j _ ↦ (isHomogeneous_X k j).C_mul _)
  have val (t) : quadricZeroCentreOutputs Q t =
      Sᵀ*ᵥ quadricZeroCentreOutputs B (T t)+(2*u*t 0) • (Sᵀ*ᵥ(M*ᵥ(D t))) := by
    funext i
    change eval t (Q i)=_
    simp only [Q,map_add,map_mul,eval_C,eval_X,NormalForms.changedOutput_vals,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,show R*ᵥ t=T t from T.toMatrix'_mulVec t]
    rw [show eval t (linForm (V.row i))=(V*ᵥt) i from by simp [linForm,Matrix.row,mulVec,dotProduct],
      show V*ᵥt=Sᵀ*ᵥ(M*ᵥ(D t)) from by rw [show V=_ from rfl,←mulVec_mulVec,←mulVec_mulVec,D.toMatrix'_mulVec]]
    rfl
  have rk := binarySpan_change B Q A E (fun s ↦ by rw [val,binary];simp [flagTailLift,S])
  have read (t) : eval t g=quadricZeroCentreModel M B (fun z ↦ eval z c) (D t) (T t) := by
    rw [show eval t g=eval (Fin.append (0:Vec k m) t) F from eval_linearPullback ..,form,map_zero,zero_add]
  have gram (x) : quad P x=u*quad M (A x) := by
    change x ⬝ᵥ (u • (Sᵀ*M*S))*ᵥ x=_
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec,
      show S *ᵥ x=A x from A.toLinearMap.toMatrix'_mulVec x,dotProduct_comm]
    rfl
  refine ⟨P,Q,g,symP,detP,qh,homogeneous_linearPullback inclusion hom,rk.symm ▸ rank,?_⟩
  intro x t
  rw [form,quadricZeroCentreModel,quadricZeroCentreModel,read,quadricZeroCentreModel,gram,val,y]
  simp only [show ∀ v w : Vec k m,dot v w=v ⬝ᵥ w from fun _ _ ↦ rfl,
    add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_add]
  have term (v : Vec k m) : (Sᵀ*ᵥv) ⬝ᵥ x=v ⬝ᵥ A x := by rw [dotProduct_comm,dotProduct_transpose_mulVec,show S*ᵥx=A x from A.toLinearMap.toMatrix'_mulVec x]
  rw [term,term]
  have ex := Pencil.quad_expand M sym (A x) (D t) 1
  simp only [one_smul,one_pow,one_mul,mul_one] at ex
  rw [ex,dotProduct_comm (M*ᵥ(D t))]
  change _=_
  dsimp only [dot,dotProduct]
  ring

end DimensionGrowth
