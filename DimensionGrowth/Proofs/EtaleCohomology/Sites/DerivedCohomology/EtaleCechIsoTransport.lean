/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCechInjectiveModules
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAutomorphismCohomology
/-! Transport of Čech exactness along isomorphic families of charts
and along an isomorphism of base schemes, for actual inverse images of sheaves. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex TauCeti.CategoryTheory
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category.{0} C] [HasFiniteProducts C] {α : Type} {R : Type} [CommRing R]
theorem exact_of_familyIso {U V : α → C} (e : ∀ i, U i ≅ V i) (P : Cᵒᵖ ⥤ ModuleCat.{0} R) (n : ℕ)
    (h : ((cechComplexFunctor V).obj P).ExactAt n) : ((cechComplexFunctor U).obj P).ExactAt n := by
  let g : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V := ⟨id, fun i ↦ (e i).hom⟩
  have : IsIso (cechComplexMap P g) := isIso_cechComplexMap P (fun i ↦ (e i).hom) (fun m a ↦ by infer_instance)
  exact (exactAt_iff_of_quasiIsoAt (cechComplexMap P g) n).1 h

variable {S Z : Scheme.{0}} (e : S ≅ Z)
def isoBaseChangeSections (P : Sheaf Z.smallEtaleTopology (ModuleCat.{0} R)) :
    P.obj ≅ (etaleBaseChange e.hom).op ⋙ ((arithmeticPullback e.hom (ModuleCat R)).obj P).obj := by
  let p := arithmeticPullback e.hom (ModuleCat.{0} R)
  let r := (etaleBaseChange e.hom).sheafPushforwardContinuous (ModuleCat R) Z.smallEtaleTopology S.smallEtaleTopology
  let adj : p ⊣ r := (etaleBaseChange e.hom).sheafAdjunctionContinuous _ _ _
  let a := arithmeticPullbackOpenRestriction (ModuleCat.{0} R) e.hom
  have : (isoRestriction e (ModuleCat.{0} R)).IsEquivalence := inferInstance
  have : p.IsEquivalence := Functor.isEquivalence_of_iso a.symm
  exact (sheafToPresheaf _ _).mapIso (asIso (adj.unit.app P))

theorem isoBaseChangeCech_exact (U : α → Z.Etale) (P : Sheaf Z.smallEtaleTopology (ModuleCat.{0} R))
    (n : ℕ) (h : ((cechComplexFunctor U).obj P.obj).ExactAt n) :
    ((cechComplexFunctor (fun i ↦ (etaleBaseChange e.hom).obj (U i))).obj
      ((arithmeticPullback e.hom (ModuleCat R)).obj P).obj).ExactAt n := by
  have hz := (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor U).mapIso (isoBaseChangeSections e P)).hom n).1 h
  exact (Functor.exactAt_cechComplexFunctor_obj_comp_iff (etaleBaseChange e.hom) U _ (fun _ _ ↦ inferInstance) n).1 hz
end DimensionGrowth.EtaleCech
