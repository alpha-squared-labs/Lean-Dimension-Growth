/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryLine
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticArtinSchreierCoinvariants
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategory.FieldFundamentalGroup
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.MorphismMap
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.GeometricallyUnibranch
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldMap

/-! The geometric generic point of an open of the binary projective line,
using the same rational function field and separable closure as the Swan
representation. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K]
local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K

/-- The generic point in the affine coordinate used for the ramification groups. -/
abbrev rationalLinePoint : Spec (.of (RatFunc K)) ⟶ binaryProjectiveLine K :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (RatFunc K))) ≫ parameterLineChart K

theorem rationalLinePoint_apply (z : Spec (.of (RatFunc K))) :
    rationalLinePoint K z = genericPoint (binaryProjectiveLine K) := by
  have affine : Spec.map (CommRingCat.ofHom (algebraMap K[X] (RatFunc K))) z =
      genericPoint (Spec (.of K[X])) := by
    rw [genericPoint_eq_bot_of_affine, Subsingleton.elim z default]
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective K[X] (RatFunc K))
  exact (congrArg (parameterLineChart K) affine).trans (genericPoint_eq_of_isOpenImmersion _)

variable {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j] [IrreducibleSpace U]

/-- The field-valued point factors through every nonempty open of the line. -/
def puncturedLineGenericPoint : Spec (.of (RatFunc K)) ⟶ U :=
  IsOpenImmersion.lift j (rationalLinePoint K) (by
    rintro _ ⟨z,rfl⟩
    exact ⟨genericPoint U, (genericPoint_eq_of_isOpenImmersion j).trans (rationalLinePoint_apply K z).symm⟩)

theorem puncturedLineGenericPoint_comp :
    puncturedLineGenericPoint K j ≫ j = rationalLinePoint K :=
  IsOpenImmersion.lift_fac ..

theorem puncturedLineGenericPoint_apply (z : Spec (.of (RatFunc K))) :
    puncturedLineGenericPoint K j z = genericPoint U := by
  apply j.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, puncturedLineGenericPoint_comp, rationalLinePoint_apply,
    genericPoint_eq_of_isOpenImmersion]

instance : IsPreimmersion (puncturedLineGenericPoint K j) := by
  have : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap K[X] (RatFunc K)))) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors K[X])
  have : IsPreimmersion (puncturedLineGenericPoint K j ≫ j) := by
    rw [puncturedLineGenericPoint_comp]
    exact inferInstanceAs (IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap K[X] (RatFunc K))) ≫ parameterLineChart K))
  exact IsPreimmersion.of_comp _ j

/-- The algebraic closure above this generic point defines a fibre functor on the given open. -/
abbrev curveGeometricGenericPoint : GeometricPoint U :=
  (algebraicClosureGeometricPoint (RatFunc K) (AlgebraicClosure (RatFunc K))).map (puncturedLineGenericPoint K j)

/-- The canonical action of the absolute Galois group of the coordinate
field on finite étale fibres on the open, by pullback to the generic point. -/
def curveGenericMonodromy : GeometricGroup K →ₜ* EtaleFundamentalGroup U (curveGeometricGenericPoint K j) :=
  (etaleFundamentalGroupMap (puncturedLineGenericPoint K j) _).comp
    (galoisEquivEtaleFundamentalGroup (RatFunc K) (GenericPoint K) (AlgebraicClosure (RatFunc K))).toContinuousMonoidHom

/-- Every geometric monodromy on the open lifts to the absolute Galois
group of the same coordinate field that defines the upper groups. -/
theorem curveGenericMonodromy_surjective : Function.Surjective (curveGenericMonodromy K j) := by
  let S := Spec (.of (RatFunc K))
  let z : S := default
  let f := puncturedLineGenericPoint K j
  let x := algebraicClosureGeometricPoint (RatFunc K) (AlgebraicClosure (RatFunc K))
  have : IsIso (S.fromSpecResidueField z) := isIso_fromSpecResidueField_of_field (RatFunc K) z
  have : IsIso (f.residueFieldMap z) := isIso_residueFieldMap_of_isPreimmersion f z
  let a := inv (S.fromSpecResidueField z) ≫ Spec.map (f.residueFieldMap z)
  have : IsIso a := inferInstanceAs (IsIso (inv (S.fromSpecResidueField z) ≫ Spec.map (f.residueFieldMap z)))
  let b := U.fromSpecResidueField (f z)
  have fac : a ≫ b = f := by
    simp [a, b, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  let surjAt (t : U) := ∀ y : GeometricPoint (Spec (U.residueField t)),
    Function.Surjective (etaleFundamentalGroupMap (U.fromSpecResidueField t) y)
  have sb : surjAt (f z) := (congrArg surjAt (puncturedLineGenericPoint_apply K j z)).mpr
    (surjective_etaleFundamentalGroupMap_fromSpecResidueField_of_isGeometricallyUnibranch U (puncturedLine_unibranch K j))
  have sa : Function.Surjective (etaleFundamentalGroupMap a x) := by
    apply surjective_etaleFundamentalGroupMap_of_section_lifting
    rintro V _ ⟨s⟩
    let l : S ⟶ V.left := s.left ≫ pullback.fst V.hom a
    have ws : s.left ≫ pullback.snd V.hom a = 𝟙 S := s.w
    have over : l ≫ V.hom = a := by
      exact (Category.assoc ..).trans ((congrArg (s.left ≫ ·) (pullback.condition (f := V.hom) (g := a))).trans
        ((Category.assoc ..).symm.trans ((congrArg (· ≫ a) ws).trans (Category.id_comp a))))
    exact ⟨MorphismProperty.Over.homMk (inv a ≫ l) ((Category.assoc ..).trans
      ((congrArg (inv a ≫ ·) over).trans (IsIso.inv_hom_id a)))⟩
  have sf : Function.Surjective (etaleFundamentalGroupMap f x) := by
    rw [← fac]
    intro ρ
    let eq := congrArg (EtaleFundamentalGroup U) (GeometricPoint.map_map a b x)
    obtain ⟨τ, hτ⟩ := sb (x.map a) (cast eq.symm ρ)
    obtain ⟨σ, rfl⟩ := sa τ
    exact ⟨σ, eq_of_heq ((etaleFundamentalGroupMap_comp a b x σ).symm.trans
      ((heq_of_eq hτ).trans (cast_heq _ _)))⟩
  exact sf.comp (galoisEquivEtaleFundamentalGroup (RatFunc K) (GenericPoint K) (AlgebraicClosure (RatFunc K))).surjective

end DimensionGrowth.Fourier
