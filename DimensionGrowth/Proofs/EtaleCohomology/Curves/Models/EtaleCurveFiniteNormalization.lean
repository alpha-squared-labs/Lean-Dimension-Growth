/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.IntegrallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.RingHom.EssFiniteType
import all TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! Finite relative normalization in a dominant generically unramified
curve cover. On an affine open the integral elements in regular sections
inject into the finite integral closure in the function field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V C : Scheme.{0}} [IsIntegral V] [IsIntegral C] (f : V ⟶ C) [IsDominant f]

/-- The pullback on generic stalks of an unramified finite-type morphism
is a finite separable extension of the actual function fields. -/
theorem unramifiedFunctionField_finite_separable [FormallyUnramified f] [LocallyOfFiniteType f] :
    letI := f.functionFieldMap.hom.toAlgebra
    FiniteDimensional C.functionField V.functionField ∧ Algebra.IsSeparable C.functionField V.functionField := by
  let := f.functionFieldMap.hom.toAlgebra
  let η := genericPoint V
  let e := C.presheaf.stalkSpecializes (specializes_of_eq f.genericPoint_eq_of_isDominant)
  have : IsIso e := (C.presheaf.stalkCongr (Inseparable.of_eq f.genericPoint_eq_of_isDominant.symm)).isIso_hom
  have et : Algebra.EssFiniteType C.functionField V.functionField := by
    rw [← RingHom.essFiniteType_algebraMap]
    rw [RingHom.algebraMap_toAlgebra,Scheme.Hom.functionFieldMap,CommRingCat.hom_comp]
    change ((f.stalkMap η).hom.comp e.hom).EssFiniteType
    exact (RingHom.FiniteType.of_surjective e.hom (asIso e).commRingCatIsoToRingEquiv.surjective).essFiniteType.comp
      (LocallyOfFiniteType.stalkMap f η)
  have un : Algebra.FormallyUnramified C.functionField V.functionField := by
    rw [← RingHom.formallyUnramified_algebraMap]
    rw [RingHom.algebraMap_toAlgebra,Scheme.Hom.functionFieldMap,CommRingCat.hom_comp]
    change ((f.stalkMap η).hom.comp e.hom).FormallyUnramified
    exact (RingHom.FormallyUnramified.of_surjective (f := e.hom)
      (asIso e).commRingCatIsoToRingEquiv.surjective).comp (FormallyUnramified.stalkMap f η)
  exact ⟨Algebra.FormallyUnramified.finite_of_free _ _,Algebra.FormallyUnramified.isSeparable _ _⟩

/-- For a locally Noetherian normal integral base, a qcqs dominant map
of integral schemes with finite separable generic extension has finite
relative normalization, even when the map itself is not finite. -/
theorem finiteNormalization_of_finiteSeparable [IsLocallyNoetherian C] [QuasiCompact f] [QuasiSeparated f]
    (normal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))
    (generic : letI := f.functionFieldMap.hom.toAlgebra
      FiniteDimensional C.functionField V.functionField ∧ Algebra.IsSeparable C.functionField V.functionField) :
    IsFinite f.fromNormalization := by
  let := f.functionFieldMap.hom.toAlgebra
  have := generic.1
  have := generic.2
  constructor
  intro U hU
  let := (f.app U).hom.toAlgebra
  rw [Scheme.Hom.fromNormalization_app f hU,CommRingCat.hom_comp,RingHom.finite_respectsIso.cancel_right_isIso,
    CommRingCat.hom_ofHom,RingHom.finite_algebraMap]
  by_cases ne : Nonempty U
  · let R := Γ(C,U)
    let S := Γ(V,f ⁻¹ᵁ U)
    let L := V.functionField
    let : Algebra R L := ((V.germToFunctionField (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
    have : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower R C.functionField L := IsScalarTower.of_algebraMap_eq fun b ↦
      (congr($(f.germToFunctionField_functionFieldMap U) b)).symm
    have := functionField_isFractionRing_of_isAffineOpen C U hU
    have : IsIntegrallyClosed R := hU.isIntegrallyClosed_iff_forall_stalk.mpr (fun x _ ↦ normal x)
    have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
    have : Module.Finite R (integralClosure R L) := IsIntegralClosure.finite R C.functionField L _
    let embedding := (IsScalarTower.toAlgHom R S L).mapIntegralClosure
    exact Module.Finite.of_injective embedding.toLinearMap (fun x y h ↦
      Subtype.ext (V.germToFunctionField_injective (f ⁻¹ᵁ U) (congrArg Subtype.val h)))
  · have empty : U = ⊥ := by
      ext x
      exact iff_of_false (fun h ↦ ne ⟨⟨x,h⟩⟩) (by simp)
    subst U
    infer_instance

/-- A dominant étale cover of a normal locally Noetherian base can be
completed by a finite normalization as soon as it is quasi-compact and separated. -/
theorem etaleCover_finiteNormalization [Etale f] [IsLocallyNoetherian C] [QuasiCompact f] [QuasiSeparated f]
    (normal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x)) : IsFinite f.fromNormalization :=
  finiteNormalization_of_finiteSeparable f normal (unramifiedFunctionField_finite_separable f)

end DimensionGrowth.EtaleCompactSections
