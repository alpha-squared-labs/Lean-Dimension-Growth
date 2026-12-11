/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericBrauerRestriction
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricFunctionField
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAbelianSliceCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericUnitsDerivedShift

/-! The actual higher direct images along a field point can be tested on finite
étale extension fields. In degree two this proves the vanishing of the generic
higher direct image of units on an integral geometric curve by Tsen's theorem. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify
local notation "Ab" => AddCommGrpCat.{0}

section Field
variable (K : Type) [Field K]
local notation "S" => Spec (.of K)
local notation "J" => (S).smallEtaleTopology
variable (V : (Spec (.of K)).Etale)
local notation "R" => schemeCoverRestriction V

private instance coverResInjective : (R).PreservesInjectiveObjects := by
  have := EtaleSlice.abelianRestriction_preservesInjectives V
  exact inferInstanceAs ((J).overPullback Ab V ⋙ (sliceSheafEquiv Ab V).functor).PreservesInjectiveObjects

private instance coverResLimits : PreservesFiniteLimits (R) := by
  have : PreservesLimitsOfSize.{0,0} (sliceSheafEquiv Ab V).functor :=
    (sliceSheafEquiv Ab V).symm.toAdjunction.rightAdjoint_preservesLimits
  exact inferInstanceAs (PreservesFiniteLimits ((J).overPullback Ab V ⋙ (sliceSheafEquiv Ab V).functor))

private instance coverResColimits : PreservesFiniteColimits (R) :=
  letI := (schemeCoverAdjunction V).leftAdjoint_preservesColimits
  inferInstance

private instance coverResAdditive : (R).Additive := ⟨rfl⟩

private theorem global_sections_onto {Y : Scheme.{0}} {A : ShortComplex (Sheaf Y.smallEtaleTopology Ab)}
    (ex : A.ShortExact) (van : Subsingleton (Sheaf.H.{0} A.X₁ 1)) :
    Function.Surjective (A.g.hom.app (op (baseObject Y))) := by
  let t : IsTerminal (baseObject Y) := IsTerminal.ofUniqueHom (fun W ↦ toBase W) (fun _ a ↦ eq_toBase a)
  intro z
  let y := (Sheaf.H.equiv₀ A.X₃ t).symm z
  have zero : Sheaf.H.δ ex 0 1 rfl y = 0 := van.elim _ _
  obtain ⟨u, hu⟩ := (Sheaf.H.exact_map_δ ex 0 1 rfl y).mp zero
  refine ⟨Sheaf.H.equiv₀ A.X₂ t u, ?_⟩
  exact (Sheaf.H.equiv₀_naturality t A.g u).trans
    ((congrArg (Sheaf.H.equiv₀ A.X₃ t) hu).trans (AddEquiv.apply_symm_apply _ _))

private theorem sections_onto_of_H1 {A : ShortComplex (Sheaf (J) Ab)} (ex : A.ShortExact)
    (h1 : Subsingleton (Sheaf.H.{0} ((R).obj A.X₁) 1)) :
    Function.Surjective (A.g.hom.app (op V)) := by
  let W := (ArtinSchreierTwist.sliceEquiv V).inverse.obj (baseObject V.left)
  let e : W.left ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) rfl
  intro z
  obtain ⟨x,hx⟩ := global_sections_onto (ex.map_of_exact (R)) h1 (A.X₃.obj.map e.hom.op z)
  refine ⟨A.X₂.obj.map e.inv.op x, (A.g.hom.naturality_apply e.inv.op x).trans ?_⟩
  refine (congrArg (A.X₃.obj.map e.inv.op) hx).trans ?_
  rw [← Functor.map_comp_apply, ← op_comp, e.inv_hom_id, op_id, Functor.map_id_apply]

/-- On an étale field neighbourhood the injective quotient shifts section cohomology. -/
theorem fieldEtale_injectiveQuotient_vanishing {A : ShortComplex (Sheaf (J) Ab)} (ex : A.ShortExact)
    [Injective A.X₂] (n : ℕ)
    (van : Subsingleton (Sheaf.H.{0} ((R).obj A.X₁) (n+2))) :
    Subsingleton (Sheaf.H.{0} ((R).obj A.X₃) (n+1)) := by
  let h := ex.map_of_exact (R)
  have acyc : Subsingleton (Sheaf.H.{0} ((R).obj A.X₂) (n+1)) := inferInstance
  apply subsingleton_of_forall_eq 0
  intro x
  have z : Sheaf.H.δ h (n+1) (n+2) rfl x = 0 := van.elim _ _
  obtain ⟨y,hy⟩ := (Sheaf.H.exact_map_δ h (n+1) (n+2) rfl x).mp z
  rw [← hy, acyc.elim y 0, map_zero]

variable {Y : Scheme.{0}} (j : Spec (.of K) ⟶ Y)
local notation "pf" => (etaleBaseChange j).sheafPushforwardContinuous Ab Y.smallEtaleTopology (J)

/-- Vanishing of the first cohomology of the kernel on the extension fields
makes the sequence epimorphic after applying direct image. -/
theorem fieldPoint_pushforward_epi_of_extensionFields {A : ShortComplex (Sheaf (J) Ab)}
    (ex : A.ShortExact)
    (van : ∀ (L : Type) [Field L] (v : Spec (.of L) ⟶ S) [Etale v],
      Subsingleton (Sheaf.H.{0} ((schemeCoverRestriction (Scheme.Etale.mk v)).obj A.X₁) 1)) :
    Epi ((pf).map A.g) := by
  let g := (pf).map A.g
  have all (U : Y.Etaleᵒᵖ) : Epi (g.hom.app U) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr
      (EtaleField.fieldEtale_section_surjective ((etaleBaseChange j).obj U.unop) A.g
        (fun L _ v _ ↦ sections_onto_of_H1 K (Scheme.Etale.mk v) ex (van L v)))
  have : Epi g.hom := NatTrans.epi_of_epi_app _
  exact inferInstanceAs (Epi g)

/-- An injective presentation with vanishing second field cohomology supplies
the epimorphism required for the next step of the Leray comparison. -/
theorem fieldPoint_injectiveQuotient_pushforward_epi {A : ShortComplex (Sheaf (J) Ab)}
    (ex : A.ShortExact) [Injective A.X₂]
    (van : ∀ (L : Type) [Field L] (v : Spec (.of L) ⟶ S) [Etale v],
      Subsingleton (Sheaf.H.{0} ((schemeCoverRestriction (Scheme.Etale.mk v)).obj A.X₁) 2))
    {E Q : Sheaf (J) Ab} (i : A.X₃ ⟶ E) (π : E ⟶ Q) (w : i ≫ π = 0)
    (h : (ShortComplex.mk i π w).ShortExact) : Epi ((pf).map π) :=
  fieldPoint_pushforward_epi_of_extensionFields K j h fun L _ v _ ↦
    fieldEtale_injectiveQuotient_vanishing K (Scheme.Etale.mk v) ex 0 (van L v)

include j in
/-- In every positive degree, vanishing on all étale extension fields forces the
higher direct image along a field-valued point to be the zero sheaf on the base. -/
theorem fieldPoint_higherDirectImage_zero_of_extensionFields (n : ℕ) (F : Sheaf (J) Ab)
    (van : ∀ (L : Type) [Field L] (v : Spec (.of L) ⟶ S) [Etale v],
      Subsingleton (Sheaf.H.{0} ((schemeCoverRestriction (Scheme.Etale.mk v)).obj F) (n+1))) :
    IsZero (((pf).rightDerived (n+1)).obj F) := by
  have : PreservesLimitsOfSize.{0,0} (pf) :=
    ((etaleBaseChange j).sheafAdjunctionContinuous Ab _ _).rightAdjoint_preservesLimits
  have : (pf).Additive := (pf).additive_of_preserves_binary_products
  induction n generalizing F with
  | zero =>
    apply EtaleBrauerLeray.isZero_rightDerived_one_of_shortExact
    intro E Q i π w ex
    exact fieldPoint_pushforward_epi_of_extensionFields K j ex van
  | succ n ih =>
    let A := ShortComplex.cokernelSequence (Injective.ι F)
    have ex : A.ShortExact := TauCeti.cokernelSequence_shortExact _
    have : Injective A.X₂ := inferInstanceAs (Injective (Injective.under F))
    apply IsZero.of_iso _ (EtaleBrauerLeray.injectiveQuotientShift ex (pf) n)
    apply ih
    intro L field v et
    exact fieldEtale_injectiveQuotient_vanishing K (Scheme.Etale.mk v) ex n (van L v)

/-- For units the slice coefficients are canonically the ordinary units on each
extension field, so no comparison of coefficient sheaves is required from the user. -/
theorem fieldPoint_units_higherDirectImage_of_extensionFields (n : ℕ)
    (van : ∀ (L : Type) [Field L] (v : Spec (.of L) ⟶ S) [Etale v],
      Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of L))) (n+1))) :
    IsZero (((pf).rightDerived (n+1)).obj (etaleUnits S)) := by
  apply fieldPoint_higherDirectImage_zero_of_extensionFields K j
  intro L field v et
  have e := (((Sheaf.functorH.{0} (Spec (.of L)).smallEtaleTopology (n+1)).mapIso
    (EtaleField.etaleNeighbourhoodUnitsIso (Scheme.Etale.mk v))).addCommGroupIsoToAddEquiv)
  exact ⟨fun x y ↦ e.injective ((van L v).elim _ _)⟩

end Field

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C]
  (p : C ⟶ Spec (.of k)) [LocallyOfFiniteType p]
local notation "η" => genericInclusion C

include p in
/-- Cohomological Tsen after every étale extension of the geometric function field. -/
theorem geometricGenericUnits_etaleField_H2 (dim : topologicalKrullDim C = 1)
    (L : Type) [Field L] (v : Spec (.of L) ⟶ Spec C.functionField) [Etale v] :
    Subsingleton (Sheaf.H.{0} (etaleUnits (Spec (.of L))) 2) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective v
  let : Algebra C.functionField L := φ.hom.toAlgebra
  have : Algebra.FiniteType C.functionField L :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstance : LocallyOfFiniteType (Spec.map φ))
  have : FiniteDimensional C.functionField L := finite_of_finite_type_of_isJacobsonRing C.functionField L
  obtain ⟨a,_,fin⟩ := EtaleField.geometricFunctionField_finite_parameter p dim
  let := a.toAlgebra
  let : FiniteDimensional (RatFunc k) C.functionField := fin
  let : Algebra (RatFunc k) L := (φ.hom.comp a).toAlgebra
  let : IsScalarTower (RatFunc k) C.functionField L := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional (RatFunc k) L := Module.Finite.trans C.functionField L
  exact EtaleField.etaleUnits_H2_subsingleton k L

include p in
/-- On a locally finite type integral curve over an algebraically closed field,
the second higher direct image of the actual generic unit sheaf is zero. -/
theorem geometricGenericUnits_secondHigherDirectImage (dim : topologicalKrullDim C = 1) :
    IsZero ((((etaleBaseChange (η)).sheafPushforwardContinuous Ab C.smallEtaleTopology
      (Spec C.functionField).smallEtaleTopology).rightDerived 2).obj (etaleUnits (Spec C.functionField))) := by
  apply fieldPoint_units_higherDirectImage_of_extensionFields C.functionField (η) 1
  exact geometricGenericUnits_etaleField_H2 p dim

end DimensionGrowth.EtaleCompactSections
