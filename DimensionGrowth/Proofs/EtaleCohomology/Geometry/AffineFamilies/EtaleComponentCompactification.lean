/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentSections
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Over

/-! Assembling separate compactifying opens of a finite disjoint union.
The resulting inclusion has the original étale cover as its source, and
pullback to each ambient summand recovers its prescribed open. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections

/- The finite-coproduct argument is adapted from the Tau Ceti contributors'
AlgebraicGeometry/Morphisms/Finite/Colimits.lean, Apache 2.0. -/
theorem finiteCoproductMorphism {X : Scheme.{0}} {I : Type} [Finite I] {Y : I → Scheme.{0}}
    {g : ∀ i, Y i ⟶ X} (finite : ∀ i, IsFinite (g i)) : IsFinite (Sigma.desc g) := by
  have : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{0}) :=
    MorphismProperty.respectsIso_of_isStableUnderComposition (fun _ _ f (_ : IsIso f) ↦ inferInstance)
  have : (MorphismProperty.overObj @IsFinite (X := X)).IsClosedUnderBinaryCoproducts := by
    refine CostructuredArrow.isClosedUnderColimitsOfShape (fun D _ ↦ colimit.cocone D)
      (fun D _ ↦ colimit.isColimit D) (fun D _ X s hs ↦ ?_) X
    have := hs ⟨.left⟩
    have := hs ⟨.right⟩
    have eq : (colimit.isColimit D).desc (Cocone.mk X s) =
        (HasColimit.isoOfNatIso (diagramIsoPair D)).hom ≫ coprod.desc (s.app ⟨.left⟩) (s.app ⟨.right⟩) := by
      rw [HasColimit.isoOfNatIso_hom_desc]
      congr
      ext ⟨_ | _⟩ <;> simp
    rw [eq]
    infer_instance
  have : (MorphismProperty.overObj @IsFinite (X := X)).IsClosedUnderColimitsOfShape (Discrete PEmpty.{1}) := by
    constructor
    intro Z hz
    obtain ⟨t⟩ := (ObjectProperty.colimitsOfShape_isEmpty_iff _ _ _).mp hz
    have : IsEmpty Z.left := isInitial_iff_isEmpty.mp ⟨t.isInitialObj (Over.forget X) Z⟩
    rw [MorphismProperty.overObj_iff (W := @IsFinite)]
    infer_instance
  have : (MorphismProperty.overObj @IsFinite (X := X)).IsClosedUnderFiniteCoproducts := .mk'
  apply (MorphismProperty.overObj @IsFinite).prop_of_isColimit
    (Over.isColimitLiftCocone _ (Sigma.desc g) (coproductIsCoproduct Y))
  rintro ⟨i⟩
  simp only [Over.lift_obj, NatTrans.comp_app, Functor.const_map_app, colimit.cocone_ι,
    colimit.ι_desc, Cofan.mk_ι_app]
  rw [MorphismProperty.overObj_iff (W := @IsFinite)]
  exact finite i

end DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleCompactSections.IntegralEtaleComponentFamily
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V U : Scheme.{0}} {p : V ⟶ U} (F : IntegralEtaleComponentFamily p)
  {C : F.ι → Scheme.{0}} (j : ∀ i, (F.opens i).toScheme ⟶ C i) [∀ i, IsOpenImmersion (j i)]

local notation "pieces" => fun i ↦ (F.opens i).toScheme
local notation "glue" => Sigma.desc (fun i ↦ (F.opens i).ι)
local instance : IsIso (Sigma.desc (fun i ↦ (F.opens i).ι)) := F.isIso_coproduct

/-- The original cover embeds in the disjoint union of the compactifying schemes. -/
def compactificationMap : V ⟶ ∐ C :=
  inv (glue) ≫ Sigma.desc (fun i ↦ j i ≫ Sigma.ι C i)

omit [∀ i, IsOpenImmersion (j i)] in
theorem compactificationMap_component (i : F.ι) :
    (F.opens i).ι ≫ F.compactificationMap j = j i ≫ Sigma.ι C i := by
  have h : (F.opens i).ι ≫ inv (glue) = Sigma.ι pieces i := by
    apply (cancel_mono (glue)).mp
    simp
  rw [compactificationMap,← Category.assoc,h,Sigma.ι_comp_desc]

theorem range_sigma_inclusion {I : Type} (B : I → Scheme.{0}) (i k : I) (y : B k) :
    Sigma.ι B k y ∈ Set.range (Sigma.ι B i) ↔ k = i := by
  constructor
  · rintro ⟨z,h⟩
    exact (congrArg _root_.Sigma.fst ((sigmaι_eq_iff B i k z y).mp h)).symm
  · rintro rfl
    exact ⟨y,rfl⟩

instance compactificationMap_open : IsOpenImmersion (F.compactificationMap j) := by
  have : IsOpenImmersion (Sigma.desc (fun i ↦ j i ≫ Sigma.ι C i)) := by
    apply isOpenImmersion_sigmaDesc
    intro i k ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,rfl⟩ ⟨z,h⟩
    exact ne ((range_sigma_inclusion C k i (j i y)).mp ⟨j k z,h⟩)
  exact inferInstanceAs (IsOpenImmersion (inv (glue) ≫ Sigma.desc (fun i ↦ j i ≫ Sigma.ι C i)))

omit [∀ i, IsOpenImmersion (j i)] in
/-- The square between a component, its compactification, and their
respective disjoint unions is cartesian. -/
theorem compactificationMap_pullback (i : F.ι) :
    IsPullback (F.opens i).ι (j i) (F.compactificationMap j) (Sigma.ι C i) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ (F.compactificationMap_component j i)
  ext x
  have hx : x ∈ ⨆ k, F.opens k := F.cover ▸ Opens.mem_top x
  obtain ⟨k,hk⟩ := Opens.mem_iSup.mp hx
  let y : (F.opens k).toScheme := ⟨x,hk⟩
  have fac : F.compactificationMap j x = Sigma.ι C k (j k y) :=
    congrArg (fun g : (F.opens k).toScheme ⟶ ∐ C ↦ g y) (F.compactificationMap_component j k)
  change F.compactificationMap j x ∈ Set.range (Sigma.ι C i) ↔ x ∈ Set.range (F.opens i).ι
  rw [fac,range_sigma_inclusion,Scheme.Opens.range_ι]
  exact ⟨fun e ↦ e ▸ hk,fun hi ↦ by
    by_contra ne
    exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr (F.disjoint ne)) hk hi⟩

omit [∀ i, IsOpenImmersion (j i)] in
/-- Finitely many punctures on each component give finitely many
punctures on the assembled compactification. -/
theorem compactificationMap_finiteBoundary (bound : ∀ i, Finite {z : C i // z ∉ Set.range (j i)}) :
    Finite {z : (∐ C : Scheme.{0}) // z ∉ Set.range (F.compactificationMap j)} := by
  let := F.finite
  have finite (i : F.ι) : ((Sigma.ι C i) '' (Set.range (j i))ᶜ).Finite :=
    (show (Set.range (j i))ᶜ.Finite from bound i).image _
  change (Set.range (F.compactificationMap j))ᶜ.Finite
  apply (Set.finite_iUnion finite).subset
  intro x hx
  obtain ⟨⟨i,y⟩,rfl⟩ := (sigmaMk C).surjective x
  rw [sigmaMk_mk] at hx ⊢
  refine Set.mem_iUnion.mpr ⟨i,⟨y,?_,rfl⟩⟩
  rintro ⟨z,rfl⟩
  exact hx ⟨(F.opens i).ι z,congrArg (fun g : (F.opens i).toScheme ⟶ ∐ C ↦ g z)
    (F.compactificationMap_component j i)⟩

end DimensionGrowth.EtaleCompactSections.IntegralEtaleComponentFamily
