/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonUniversalCompleteIntersection
public import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
import StacksFrontier.AlgebraicGeometry.Blowup.ProjRegrading
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! The geometric fibres of the proper family of complete intersections.
The base-change isomorphism of graded coordinate rings works for mixed
degrees and arbitrary coefficient maps, including non-flat reductions. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n r : ℕ}
    (fs : Fin r → Poly R n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "fsS" => fun i ↦ MvPolynomial.map (algebraMap R S) (fs i)
local notation "I" => equationsIdeal R fs ds hom
local notation "J" => equationsIdeal S (fsS) ds (fun i ↦ (hom i).map _)
local notation "Q" => Katz.quotientPieces (I)
local notation "Q'" => Katz.quotientPieces (J)
local notation "T" => Stacks.ProjBaseChange.grading (Q) S

theorem extendedIdeal :
    (J).toIdeal = ((I).toIdeal.map (Algebra.TensorProduct.includeRight (A := S) (R := R))).map
      (MvPolynomial.algebraTensorAlgEquiv R S : S ⊗[R] Poly R n ≃ₐ[S] Poly S n) := by
  let j : Poly R n →+* S ⊗[R] Poly R n := Algebra.TensorProduct.includeRight.toRingHom
  let e := (MvPolynomial.algebraTensorAlgEquiv R S (σ := Fin n)).toRingEquiv.toRingHom
  change (J).toIdeal = ((I).toIdeal.map j).map e
  rw [Ideal.map_map]
  have h : e.comp j = MvPolynomial.map (algebraMap R S) := by
    apply RingHom.ext
    intro p
    change MvPolynomial.algebraTensorAlgEquiv R S (1 ⊗ₜ[R] p) = _
    simp
  rw [h]
  change Ideal.span (Set.range (fsS)) = Ideal.map _ (Ideal.span (Set.range fs))
  rw [Ideal.map_span,← Set.range_comp']

/-- The homogeneous coordinate ring after coefficient change. -/
def fibreAlgebra : S ⊗[R] (Poly R n ⧸ (I).toIdeal) ≃ₐ[S] Poly S n ⧸ (J).toIdeal :=
  (Algebra.TensorProduct.tensorQuotientEquiv S (Poly R n) S (I).toIdeal).trans
    (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv R S) (extendedIdeal fs ds hom))

private theorem fibreAlgebra_tmul (s : S) (p : Poly R n) :
    fibreAlgebra fs ds hom (s ⊗ₜ[R] Ideal.Quotient.mk (I).toIdeal p) =
      s • Ideal.Quotient.mk (J).toIdeal (MvPolynomial.map (algebraMap R S) p) := by
  simp [fibreAlgebra,Algebra.TensorProduct.tensorQuotientEquiv_apply_tmul]
  exact map_smul (Ideal.Quotient.mkₐ S (J).toIdeal).toLinearMap s _

def fibreGraded : (T) →+*ᵍ (Q') where
  __ := (fibreAlgebra fs ds hom).toRingEquiv.toRingHom
  map_mem {i x} hx := by
    let φ : S ⊗[R] (Poly R n ⧸ (I).toIdeal) →ₗ[S] Poly S n ⧸ (J).toIdeal :=
      { toFun := fibreAlgebra fs ds hom
        map_add' := map_add _
        map_smul' := (fibreAlgebra fs ds hom).map_smul' }
    let q := ((Q') i).comap φ
    suffices h : ((Q) i).baseChange S ≤ q from h hx
    apply Submodule.baseChange_le_iff_le_comap.mpr
    rintro y ⟨p,hp,rfl⟩
    change fibreAlgebra fs ds hom ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk _ p) ∈ (Q') i
    rw [fibreAlgebra_tmul,one_smul]
    exact ⟨_,(MvPolynomial.mem_homogeneousSubmodule _ _).mpr
      (((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp).map _),rfl⟩

private def fibreGradedInv : (Q') →+*ᵍ (T) where
  __ := (fibreAlgebra fs ds hom).symm.toRingEquiv.toRingHom
  map_mem {i x} hx := by
    let e := fibreAlgebra (S := S) fs ds hom
    let a := e.symm x
    let g := fibreGraded (S := S) fs ds hom
    have lift : g a = x := e.apply_symm_apply x
    have part := g.map_directSumDecompose (x := a) (i := i)
    rw [lift,DirectSum.decompose_of_mem_same (Q') hx] at part
    have eq : (DirectSum.decompose (T) a i).val = a := e.injective (part.trans lift.symm)
    change a ∈ (T) i
    rw [← eq]
    exact (DirectSum.decompose (T) a i).property

/-- Extension of scalars on the original homogeneous quotient. -/
def fibreCoefficientMap : (Q) →+*ᵍ (Q') :=
  (fibreGraded (S := S) fs ds hom).comp (Stacks.ProjBaseChange.includeRight (Q) S)

theorem fibreCoefficientMap_mk (p : Poly R n) :
    fibreCoefficientMap (S := S) fs ds hom (Ideal.Quotient.mk (I).toIdeal p) =
      Ideal.Quotient.mk (J).toIdeal (MvPolynomial.map (algebraMap R S) p) := by
  change fibreAlgebra fs ds hom ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk (I).toIdeal p) = _
  rw [fibreAlgebra_tmul,one_smul]

theorem fibreCoefficientMap_irrelevant :
    HomogeneousIdeal.irrelevant (Q') ≤
      (HomogeneousIdeal.irrelevant (Q)).map (fibreCoefficientMap (S := S) fs ds hom) := by
  let e := fibreGraded (S := S) fs ds hom
  let f := fibreGradedInv (S := S) fs ds hom
  have eqn : e.comp f = GradedRingHom.id (Q') := GradedRingHom.ext (fibreAlgebra fs ds hom).apply_symm_apply
  have he := Stacks.GradedRegrading.irrelevant_le_map_of_comp_eq_id eqn
  exact HomogeneousIdeal.irrelevant_le_map_comp (Stacks.ProjBaseChange.irrelevant_le_map (Q) S) he

/-- Projection to the original projective scheme on extending coefficients. -/
def fibreBaseProjection : Proj (Q') ⟶ Proj (Q) :=
  Proj.map (fibreCoefficientMap fs ds hom) (fibreCoefficientMap_irrelevant fs ds hom)

theorem fibreBaseProjection_isPullback :
    IsPullback (fibreBaseProjection fs ds hom) (projectiveProjection S (fsS) ds (fun i ↦ (hom i).map _))
      (projectiveProjection R fs ds hom) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let e := fibreGraded (S := S) fs ds hom
  let f := fibreGradedInv (S := S) fs ds hom
  have left : f.comp e = GradedRingHom.id (T) := GradedRingHom.ext (fibreAlgebra fs ds hom).symm_apply_apply
  have right : e.comp f = GradedRingHom.id (Q') := GradedRingHom.ext (fibreAlgebra fs ds hom).apply_symm_apply
  have he := Stacks.GradedRegrading.irrelevant_le_map_of_comp_eq_id right
  have hf := Stacks.GradedRegrading.irrelevant_le_map_of_comp_eq_id left
  let g := e.comp (Stacks.ProjBaseChange.includeRight (Q) S)
  have hg := HomogeneousIdeal.irrelevant_le_map_comp (Stacks.ProjBaseChange.irrelevant_le_map (Q) S) he
  have square := Stacks.ProjBaseChange.isPullback_map_of_baseChange (Q) S
    (f := g) hg (e := e) he (e' := f) hf left right rfl
  have over : Proj.map e he ≫ Proj.toSpecZero (T) ≫ Spec.map (CommRingCat.ofHom (algebraMap S ((T) 0))) =
      projectiveProjection S (fsS) ds (fun i ↦ (hom i).map _) := by
    rw [Proj.map_toSpecZero_assoc,← Spec.map_comp]
    congr 2
    ext s
    change fibreAlgebra fs ds hom (s ⊗ₜ[R] Ideal.Quotient.mk (I).toIdeal 1) =
      Ideal.Quotient.mk (J).toIdeal (MvPolynomial.C s)
    rw [fibreAlgebra_tmul,map_one]
    change (s : S) • (Ideal.Quotient.mkₐ S (J).toIdeal) 1 = (Ideal.Quotient.mkₐ S (J).toIdeal) (MvPolynomial.C s)
    let π := Ideal.Quotient.mkₐ S (J).toIdeal
    exact (map_smul π.toLinearMap (s : S) (1 : Poly S n)).symm.trans
      (congrArg π (by simp [MvPolynomial.smul_eq_C_mul] : (s : S) • (1 : Poly S n) = MvPolynomial.C s))
  rwa [over] at square

/-- The original coordinate projection specialized to the given
coefficient algebra is the projection defined by the mapped equations. -/
theorem projectiveProjection_baseChange :
    ∃ g, IsPullback g (projectiveProjection S (fsS) ds (fun i ↦ (hom i).map _))
      (projectiveProjection R fs ds hom) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  ⟨_,fibreBaseProjection_isPullback fs ds hom⟩

end BaseChange

/-- Every homogeneous system of the given multi-degree is the
scheme-theoretic fibre of the single integral family. -/
theorem projectiveProjection_specializeRing {n r b : ℕ} {k : Type} [CommRing k] (fs : Fin r → Poly k n)
    (ds : Fin r → Fin (b+1)) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) :
    ∃ g, IsPullback g (projectiveProjection k fs (fun i ↦ (ds i).val) hom)
      (projectiveProjection (ParameterRing n r b) (universalForms ds) (fun i ↦ (ds i).val)
        (fun _ ↦ homogeneousComponent_mem ..))
      (Spec.map (CommRingCat.ofHom (specializeCoefficients fs))) := by
  let := (specializeCoefficients (b := b) fs).toAlgebra
  have eq : (fun i ↦ MvPolynomial.map (algebraMap (ParameterRing n r b) k) (universalForms ds i)) = fs :=
    funext (specialize_universalForms fs ds hom)
  have h := projectiveProjection_baseChange (n := n) (r := r) (R := ParameterRing n r b) (S := k)
    (universalForms ds) (fun i ↦ (ds i).val)
    (fun _ ↦ homogeneousComponent_mem ..)
  let P (g : Fin r → Poly k n) (hg : ∀ i, (g i).IsHomogeneous (ds i)) :=
    ∃ f, IsPullback f (projectiveProjection k g (fun i ↦ (ds i).val) hg)
      (projectiveProjection (ParameterRing n r b) (universalForms ds) (fun i ↦ (ds i).val)
        (fun _ ↦ homogeneousComponent_mem ..)) (Spec.map (CommRingCat.ofHom (specializeCoefficients fs)))
  have transport {g g' : Fin r → Poly k n} (eqg : g = g') {hg hg'} : P g hg → P g' hg' := by
    cases eqg
    exact id
  exact transport eq h

/-- Every homogeneous system of the given multi-degree is the
scheme-theoretic fibre of the single integral family. -/
theorem projectiveProjection_specialize {n r b : ℕ} {k : Type} [Field k] (fs : Fin r → Poly k n)
    (ds : Fin r → Fin (b+1)) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) :
    ∃ g, IsPullback g (projectiveProjection k fs (fun i ↦ (ds i).val) hom)
      (projectiveProjection (ParameterRing n r b) (universalForms ds) (fun i ↦ (ds i).val)
        (fun _ ↦ homogeneousComponent_mem ..))
      (Spec.map (CommRingCat.ofHom (specializeCoefficients fs))) :=
  projectiveProjection_specializeRing fs ds hom

/-- Pulling the integral family back along the actual geometric parameter
point gives the projective intersection over the algebraic closure. -/
theorem projectiveProjection_geometricFibre {n r b : ℕ} {k : Type} [Field k] (fs : Fin r → Poly k n)
    (ds : Fin r → Fin (b+1)) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) :
    ∃ g, IsPullback g (projectiveProjection (Alg k) (fun i ↦ geometric (fs i))
        (fun i ↦ (ds i).val) (fun i ↦ (hom i).map _))
      (projectiveProjection (ParameterRing n r b) (universalForms ds) (fun i ↦ (ds i).val)
        (fun _ ↦ homogeneousComponent_mem ..)) (parameterPoint fs).hom := by
  obtain ⟨a,base⟩ := projectiveProjection_baseChange (S := Alg k) fs (fun i ↦ (ds i).val) hom
  obtain ⟨b,coeff⟩ := projectiveProjection_specialize fs ds hom
  refine ⟨a ≫ b,?_⟩
  simpa only [parameterPoint, geometric, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    using base.paste_horiz coeff

end DimensionGrowth.Marmon
