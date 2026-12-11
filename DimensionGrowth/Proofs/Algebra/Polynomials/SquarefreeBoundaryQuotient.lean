/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.RepeatedBoundaryDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.GeometricBinarySectionModel
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A cubic section whose tangential outputs vanish factors through the
two original normal directions. Singular codimension three forces this
binary quotient to be squarefree and determines its whole vertex. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Restriction to any subspace H factors through its quotient by a
space of translations, with a linear quotient map in the original coordinates. -/
theorem translation_quotientForm {k : Type} [Field k] {n m : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (S H : Submodule k (Vec k n)) (inside : S≤H)
    (width : finrank k S+m=finrank k H) (translate : ∀ x∈H,∀ h∈S,eval (x+h) F=eval x F) :
    ∃ (L : Vec k n →ₗ[k] Vec k m) (G : Poly k m), G.IsHomogeneous 3 ∧
      Function.Surjective (L.comp H.subtype) ∧ (∀ x∈H,L x=0 ↔ x∈S) ∧
      ∀ x∈H,eval x F=eval (L x) G := by
  let U := S.comap H.subtype
  have du : finrank k U = finrank k S := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr inside]
  have size := U.finrank_quotient_add_finrank
  let e := (finBasisOfFinrankEq k (H ⧸ U) (show finrank k (H ⧸ U) = m by omega)).equivFun
  let f := e.toLinearMap.comp U.mkQ
  have onto : Function.Surjective f := e.surjective.comp U.mkQ_surjective
  obtain ⟨J,right⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  obtain ⟨T,left⟩ := H.subtype.exists_leftInverse_of_injective H.ker_subtype
  let L := f.comp T
  have restrict : L.comp H.subtype = f := by rw [show L=f.comp T from rfl,LinearMap.comp_assoc,left,LinearMap.comp_id]
  have agrees (z : H) : L z.val = f z := DFunLike.congr_fun restrict z
  have ker (z : H) : f z = 0 ↔ z.val ∈ S := by
    change e (U.mkQ z) = 0 ↔ z ∈ U
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero U
  let lift := H.subtype.comp J
  refine ⟨L,linearPullback lift F,homogeneous_linearPullback lift hom,restrict ▸ onto,
    fun z hz ↦ (agrees ⟨z,hz⟩) ▸ ker ⟨z,hz⟩,?_⟩
  intro x hx
  let z : H := ⟨x,hx⟩
  have residual : (z-J (L x)).val ∈ S := (ker _).mp (by
    rw [map_sub,show f (J (L x))=L x from DFunLike.congr_fun right _,agrees z,sub_self])
  have invariant := translate (lift (L x)) (J _).property (z-J (L x)).val residual
  rw [eval_linearPullback]
  have cancel : lift (L x)+(z-J (L x)).val=x := by
    change (J (L x)).val+(x-(J (L x)).val)=x
    abel
  rwa [cancel] at invariant

/-- Quotient a hyperplane section by any space of translation directions.
The quotient map is extended to the ambient space so that pullback of
equations on the quotient is available in the original coordinates. -/
theorem sectionVertex_quotientForm {k : Type} [Field k] [CharZero k] {n m : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (S H : Submodule k (Vec k n)) (inc : S ≤ sectionVertexSpace F H)
    (hyper : finrank k H + 1 = n) (width : finrank k S + m = finrank k H) :
    ∃ (L : Vec k n →ₗ[k] Vec k m) (G : Poly k m), G.IsHomogeneous 3 ∧
      Function.Surjective (L.comp H.subtype) ∧ (∀ x ∈ H, L x = 0 ↔ x ∈ S) ∧
      ∀ x ∈ H, eval x F = eval (L x) G := by
  exact translation_quotientForm hom S H (fun _ h ↦ (inc h).1) width
    (fun x hx v hv ↦ (sectionVertex_invariant F H hyper).2.2 x hx v (inc hv))

private theorem normalFlag_noBoundarySquare {K : Type} [Field K] {n R : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3) {A S H : Submodule (Alg K) (Vec (Alg K) n)}
    (flag : normalFlag (geometric F) A S H R) (W L : Poly (Alg K) n)
    (hw : W.IsHomogeneous 1) (hl : L.IsHomogeneous 1) :
    ¬ ∀ x ∈ H, eval x (geometric F) = (eval x W)^2 * eval x L := by
  obtain ⟨_,_,_,y,_,nonzero,_,hyper,_,_,_⟩ := flag
  let f := dotProductEquiv (Alg K) (Fin n) y
  have nz : functionalPolynomial f ≠ 0 := by
    intro zero
    apply nonzero
    apply (dotProductEquiv (Alg K) (Fin n)).map_eq_zero_iff.mp
    exact LinearMap.ext fun x ↦ (eval_functionalPolynomial f x).symm.trans (by rw [zero,map_zero]; rfl)
  intro values
  apply codimThree_noSquaredLinearFactor hom cod (functionalPolynomial f) W L
    (functionalPolynomial_hom f) nz hw hl
  intro x hx
  rw [eval_functionalPolynomial] at hx
  exact values x ((Set.ext_iff.mp hyper x).mpr hx)

/-- With no tangential outputs the five-space is exactly the section
vertex. An extra vertex would leave only a unary cubic on the hyperplane,
incompatible with singular codimension three. -/
theorem zeroOutput_sectionVertex {K : Type} [Field K] [CharZero K] {n R : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3) {A S H : Submodule (Alg K) (Vec (Alg K) n)}
    (flag : normalFlag (geometric F) A S H R) (width : finrank (Alg K) S + 2 = finrank (Alg K) H)
    (zero : S ≤ sectionVertexSpace (geometric F) H) : sectionVertexSpace (geometric F) H = S := by
  apply le_antisymm _ zero
  intro v hv
  by_contra off
  let U := S ⊔ (Alg K) ∙ v
  have du : finrank (Alg K) U = finrank (Alg K) S+1 := Submodule.finrank_sup_span_singleton off
  obtain ⟨L,G,hG,_,_,values⟩ := sectionVertex_quotientForm (hom.map _) U H
    (sup_le zero ((Submodule.span_singleton_le_iff_mem ..).mpr hv)) flag.2.2.1 (m := 1) (by omega)
  let f := (LinearMap.proj (0 : Fin 1)).comp L
  let a := eval (1 : Vec (Alg K) 1) G
  apply normalFlag_noBoundarySquare hom cod flag (functionalPolynomial f) (functionalPolynomial (a • f))
    (functionalPolynomial_hom _) (functionalPolynomial_hom _)
  intro x hx
  have coordinates : L x = f x • (1 : Vec (Alg K) 1) := by
    funext i
    fin_cases i
    simp [f]
  change ∀ x ∈ H, eval x (geometric F) = eval (L x) G at values
  rw [values x hx,coordinates,hG.eval_smul,eval_functionalPolynomial,eval_functionalPolynomial]
  change (f x)^3*a=(f x)^2*(a*f x)
  ring

/-- The top terms of any nontrivial square divisor of a homogeneous
cubic give a repeated homogeneous linear factor. This works in the
chosen coordinates even when the original divisor has a constant term. -/
theorem cubic_squareFactor_of_not_squarefree {k : Type} [Field k] [CharZero k] {m : ℕ} {G : Poly k m}
    (hom : G.IsHomogeneous 3) (nz : G ≠ 0) (bad : ¬Squarefree G) :
    ∃ W L : Poly k m, W.IsHomogeneous 1 ∧ L.IsHomogeneous 1 ∧ G = W^2*L := by
  classical
  obtain ⟨P,fail⟩ := not_forall.mp bad
  obtain ⟨dvd,nu⟩ := not_imp.mp fail
  obtain ⟨D,eq⟩ := dvd
  have prod : P*P*D ≠ 0 := eq ▸ nz
  have np := left_ne_zero_of_mul (left_ne_zero_of_mul prod)
  have nd := right_ne_zero_of_mul prod
  have positive : 0 < P.totalDegree := by
    by_contra! le
    have c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero le)
    have nc : P.coeff 0 ≠ 0 := fun z ↦ np (by rw [c,z,map_zero])
    exact nu (c ▸ nc.isUnit.map C)
  have degrees := congrArg totalDegree eq
  rw [hom.totalDegree nz,totalDegree_mul_of_isDomain (mul_ne_zero np np) nd,
    totalDegree_mul_of_isDomain np np] at degrees
  obtain ⟨u,_,pu⟩ := affine_linear_of_degree_one P (by omega)
  obtain ⟨v,_,dv⟩ := affine_linear_of_degree_one D (by omega)
  obtain ⟨b,pform⟩ : ∃ b : k, P=C b+linForm u := ⟨_,pu⟩
  obtain ⟨d,dform⟩ : ∃ d : k, D=C d+linForm v := ⟨_,dv⟩
  have linear (a : Vec k m) : (linForm a).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin m) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _
  refine ⟨linForm u,linForm v,linear u,linear v,MvPolynomial.funext fun x ↦ ?_⟩
  have samples (t : k) := congrArg (eval (t • x)) eq
  simp only [pform,dform,map_mul,map_add,eval_C,hom.eval_smul,(linear u).eval_smul,(linear v).eval_smul,
    pow_one] at samples
  simp only [map_mul,map_pow]
  linear_combination (samples 2 - 3*samples 1 + 3*samples 0 - samples (-1))/6

/-- The actual binary presentation of the original cubic section over
the algebraic closure. The codimension assumption supplies squarefreeness
also in the further algebraic closure used in the definition. -/
theorem zeroOutput_binarySquarefree {K : Type} [Field K] [CharZero K] {n R : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3) {A S H : Submodule (Alg K) (Vec (Alg K) n)}
    (flag : normalFlag (geometric F) A S H R) (width : finrank (Alg K) S + 2 = finrank (Alg K) H)
    (zero : S ≤ sectionVertexSpace (geometric F) H) : binarySquarefreeOn (geometric F) S H := by
  obtain ⟨L,G,hG,onto,ker,values⟩ := sectionVertex_quotientForm (hom.map _) S H zero flag.2.2.1 width
  change ∀ x ∈ H, eval x (geometric F) = eval (L x) G at values
  have nz : G ≠ 0 := by
    intro vanish
    apply normalFlag_noBoundarySquare hom cod flag 0 0 (isHomogeneous_zero ..) (isHomogeneous_zero ..)
    intro x hx
    simp [values x hx,vanish]
  have squarefree : Squarefree G := by
    by_contra bad
    obtain ⟨W,T,hw,ht,eq⟩ := cubic_squareFactor_of_not_squarefree hG nz bad
    apply normalFlag_noBoundarySquare hom cod flag (linearPullback L W) (linearPullback L T)
      (homogeneous_linearPullback L hw) (homogeneous_linearPullback L ht)
    intro x hx
    rw [values x hx,eq,map_mul,map_pow,eval_linearPullback,eval_linearPullback]
  let e := RingEquiv.ofBijective (algebraMap (Alg K) (Alg (Alg K))) IsAlgClosed.algebraMap_bijective_of_isIntegral
  have lifted : MvPolynomial.map e.symm.toRingHom (geometric G) = G := by
    rw [geometric,MvPolynomial.map_map,show e.symm.toRingHom.comp (algebraMap (Alg K) (Alg (Alg K))) = RingHom.id _ from
      RingHom.ext e.symm_apply_apply,MvPolynomial.map_id]
  exact ⟨L.comp H.subtype,G,onto,mvSquarefree_of_map e.symm.toRingHom (by rw [lifted]; exact squarefree),hG,nz,
    fun x ↦ ker x.val x.property,fun x ↦ values x.val x.property⟩

end DimensionGrowth
