/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictStalkCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleSliceCohomology

/-! All-degree continuity of sections on cofiltered limits of affine étale charts. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits ZeroObject AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections EtaleBaseChange EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X : Scheme.{0}} {J : Type} [SmallCategory J] [IsCofiltered J]
    (D : J ⥤ X.Etale) (c : Cone (D ⋙ Scheme.Etale.forget X)) {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "s" => c.pt.hom
local notation "sec" S:arg => (sheafSections (Scheme.smallEtaleTopology S) M).obj (op (baseObject S))
local notation "U" => arithmeticPullback (s) M
local notation "T" => sheafToPresheaf X.smallEtaleTopology M ⋙ ((Functor.whiskeringLeft _ _ M).obj D.op)
local notation "L" => (colim : (Jᵒᵖ ⥤ M) ⥤ M)
local notation "H" => kanStages D c (s) (baseObject c.pt.left) (etaleLimitTerminalPresentation D c)

/-- On coefficients the filtered colimit of the stage sections maps naturally to sections on the limit. -/
def etaleLimitSectionsNat : (T) ⋙ (L) ⟶ (U) ⋙ sec c.pt.left where
  app F := chartSectionComparison (s) F (H)
  naturality {F G} h := by
    apply colimit.hom_ext
    intro i
    change colimit.ι _ i ≫ colim.map _ ≫ chartSectionComparison (s) G (H) =
      colimit.ι _ i ≫ chartSectionComparison (s) F (H) ≫ ((U).map h).hom.app _
    rw [colimit.ι_map_assoc,← Category.assoc]
    have lhs := colimit.ι_desc (chartSectionCocone (s) G (H)) i
    have rhs := colimit.ι_desc (chartSectionCocone (s) F (H)) i
    exact (congrArg (_ ≫ ·) lhs).trans ((chartSection_coeff (s) h (etaleStageLeg D c i.unop)).trans
      (congrArg (· ≫ _) rhs.symm))

/-- For an inverse limit of affine étale objects, sections after pullback are naturally the filtered colimit of stage sections. -/
def etaleLimitSectionsIso [IsAffine X] [aff : ∀ j, IsAffine (D.obj j).left] (lim : IsLimit c) :
    (T) ⋙ (L) ≅ (U) ⋙ sec c.pt.left := by
  let t := etaleLimitSectionsNat (R := R) D c
  have (F : _) : IsIso (t.app F) := (ConcreteCategory.isIso_iff_bijective _).mpr (etaleLimit_sectionComparison_bijective D c lim F)
  exact NatIso.ofComponents (fun F ↦ asIso (t.app F)) (fun h ↦ t.naturality h)

/-- Evaluation of the derived stage diagram is the cohomology on this particular étale chart. -/
def etaleLimitStageCohomology (F : Sheaf X.smallEtaleTopology M) (q : ℕ) (i : J) :
    (((T).rightDerived q).obj F).obj (op i) ≅
      ((sec (D.obj i).left).rightDerived q).obj ((arithmeticPullback (D.obj i).hom M).obj F) := by
  let I := InjectiveResolution.of F
  let A := ((T).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let E := (evaluation Jᵒᵖ M).obj (op i)
  let S := (sheafSections X.smallEtaleTopology M).obj (op (D.obj i))
  exact E.mapIso (I.isoRightDerivedObj (T) q) ≪≫ ((A.sc q).mapHomologyIso E).symm ≪≫
    (I.isoRightDerivedObj S q).symm ≪≫ EtaleSlice.etaleObjectCohomology _ F q

set_option maxHeartbeats 800000 in
/-- All cohomology groups commute with a cofiltered limit of affine étale test charts;
the coefficients on the limit are the inverse image of the given module sheaf. -/
@[no_expose] def etaleLimitCohomology [IsAffine X] [aff : ∀ j, IsAffine (D.obj j).left] (lim : IsLimit c) (q : ℕ) :
    (T).rightDerived q ⋙ (L) ≅ (U) ⋙ (sec c.pt.left).rightDerived q := by
  have : ∀ i, IsAffine (((D ⋙ Scheme.Etale.forget X) ⋙ Over.forget X).obj i) := aff
  have : IsAffine c.pt.left := Scheme.isAffine_of_isLimit ((Over.forget X).mapCone c) (isLimitOfPreserves (Over.forget X) lim)
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) (s)
  have : (L).Additive := (L).additive_of_preserves_binary_products
  refine DerivedComparison.isoOfAcyclicResolutions (T) (L) (U) (sec c.pt.left) (etaleLimitSectionsIso D c lim) ?_ q
  intro A I K u _
  exact map_quasiIso_on_acyclicClass (sec c.pt.left) (affineCechAcyclic (Z := c.pt.left) R)
    (affineCechAcyclic_injective (Z := c.pt.left) R 0) (fun _ _ a b ↦ affineCechAcyclic_biprod _ _ a b)
    (fun S hs h₁ h₂ ↦ affineCechAcyclic_quotient S hs h₁ h₂)
    (fun S hs h₁ _ ↦ affineCech_sections_shortExact S hs h₁) u
    (fun n ↦ etaleLimit_injective_affineCechAcyclic D c (I.cocomplex.X n) lim)
    (fun n ↦ affineCechAcyclic_injective R (K.cocomplex.X n))

theorem etaleLimitCohomology_zero [IsAffine X] [aff : ∀ j, IsAffine (D.obj j).left] (lim : IsLimit c)
    (F : Sheaf X.smallEtaleTopology M) (q : ℕ)
    (zero : ∀ i, IsZero (((sec (D.obj i).left).rightDerived q).obj ((arithmeticPullback (D.obj i).hom M).obj F))) :
    IsZero (((sec c.pt.left).rightDerived q).obj ((U).obj F)) := by
  let A := ((T).rightDerived q).obj F
  have all (i : Jᵒᵖ) : IsZero (A.obj i) := (zero i.unop).of_iso (etaleLimitStageCohomology D F q i.unop)
  have hc : IsZero (colimit A) := (IsZero.iff_id_eq_zero _).mpr (by
    apply colimit.hom_ext
    intro i
    exact (all i).eq_of_src _ _)
  exact hc.of_iso ((etaleLimitCohomology D c lim q).app F).symm
end DimensionGrowth.EtaleField
