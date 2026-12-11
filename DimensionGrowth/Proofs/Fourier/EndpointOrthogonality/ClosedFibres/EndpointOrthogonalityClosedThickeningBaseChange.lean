/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitThickeningBaseChange
public import StacksFrontier.AlgebraicGeometry.Etale.LiftAcrossClosedImmersion

/-! Higher direct image commutes with arbitrary surjective closed immersions.
Stacks 04FW gives a Zariski cover of each étale neighbourhood by liftable
neighbourhoods, so no retraction or finiteness of the nil-ideal is required. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (i : X ⟶ Y)

/-- Étale neighbourhoods obtained by base change through a closed immersion
cover the whole small étale site of the closed subscheme (Stacks 04FW). -/
theorem closedImmersion_coverDense [IsClosedImmersion i] :
    (etaleBaseChange i).IsCoverDense X.smallEtaleTopology where
  is_cover V := by
    let : Etale V.hom := V.prop
    obtain ⟨W,U,f,hf,over⟩ :=
      Stacks.Etale.exists_etale_openCover_isomorphic_pullback_of_isClosedImmersion.{0,0} i V.hom
    apply (covering_iff _).mpr
    intro x
    let j := W.idx x
    obtain ⟨w,hw⟩ := W.covers x
    obtain ⟨e,he⟩ := over j
    let A : Y.Etale := MorphismProperty.Over.mk ⊤ (f j) (hf j)
    let h : (etaleBaseChange i).obj A ⟶ V := MorphismProperty.Over.homMk
      (e.inv ≫ W.f j) (by rw [Category.assoc,← he,Iso.inv_hom_id_assoc]; rfl)
    exact ⟨_,h,e.hom w,Presieve.in_coverByImage _ h,by
      change (e.hom ≫ e.inv ≫ W.f j) w = x
      simpa using hw⟩

variable (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation:max "pf" f:arg => EtaleBaseChange.push f Λ
local notation:max "pb" f:arg => arithmeticPullback f M

/-- Arithmetic inverse image along a surjective map is conservative. -/
theorem surjectivePullback_reflectsIsomorphisms [Surjective i] : (pb i).ReflectsIsomorphisms where
  reflects {F G} h hh := by
    let s (x : X) := geometricPoint x ≫ i
    let pts := Scheme.isConservative_pointSmallEtale s (by
      ext y
      simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
      obtain ⟨x,hx⟩ := i.surjective y
      exact ⟨x,default,by simpa [s,Scheme.Hom.comp_apply,geometricPoint_image] using hx⟩)
    apply ((pts.jointlyReflectIsomorphisms M).isIso_iff _).mpr
    rintro ⟨_,⟨x⟩⟩
    change IsIso ((Scheme.pointSmallEtale (s x)).sheafFiber.map h)
    rw [← NatIso.naturality_2 (arithmeticPullbackStalk i M (geometricPoint x)).symm h]
    simp only [Functor.comp_map]
    infer_instance

variable [IsClosedImmersion i] [Surjective i]

/-- Restriction of module sheaves to a thick closed subscheme is an
equivalence, with direct image as inverse. -/
def closedThickeningSheafEquivalence : Sheaf Y.smallEtaleTopology M ≌ Sheaf X.smallEtaleTopology M := by
  haveI := closedImmersion_coverDense i
  haveI : (etaleBaseChange i).Full := ⟨fun {A B} ↦ (thickeningEtale_map_bijective i A B).surjective⟩
  let adj := (etaleBaseChange i).sheafAdjunctionContinuous M Y.smallEtaleTopology X.smallEtaleTopology
  haveI := surjectivePullback_reflectsIsomorphisms i Λ
  haveI : IsIso adj.unit := (NatTrans.isIso_iff_isIso_app _).mpr fun F ↦ by
    have : IsIso ((pb i).map (adj.unit.app F)) :=
      inferInstanceAs (IsIso ((whiskerRight adj.unit (pb i)).app F))
    exact isIso_of_reflects_iso _ (pb i)
  exact adj.toEquivalence

variable {V Z : Scheme.{0}} (p : V ⟶ Y) {a : Z ⟶ V} {b : Z ⟶ X}

/-- Arbitrary nil thickenings give base change on all classical higher direct
images, without a splitting, for all module coefficients and all morphisms. -/
def closedThickeningHigherIso (sq : IsPullback a b p i)
    (F : Sheaf V.smallEtaleTopology M) (d : ℕ) :
    (pb i).obj (((pf p).rightDerived d).obj F) ≅
      ((pf b).rightDerived d).obj ((pb a).obj F) := by
  haveI : IsClosedImmersion a := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq.flip inferInstance
  haveI : Surjective a := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
  let e := closedThickeningSheafEquivalence i Λ
  let t := closedThickeningSheafEquivalence a Λ
  haveI : (pf i).IsEquivalence := e.isEquivalence_inverse
  haveI : (pf a).IsEquivalence := t.isEquivalence_inverse
  let q := thickeningPushComp Λ b i (a ≫ p) sq.w.symm ≪≫ (thickeningPushComp Λ a p (a ≫ p) rfl).symm
  let G := (pb a).obj F
  let c := (EtaleBaseChange.exactPostcomp (pf b) (pf i) ((pf a) ⋙ (pf p)) q d).app G ≪≫
    derivedPrecompEquivalence (pf a) (pf p) G d ≪≫ ((pf p).rightDerived d).mapIso (t.unitIso.app F).symm
  exact (pb i).mapIso c.symm ≪≫ e.counitIso.app _

/-- Vanishing in a fixed degree can be tested on any schematically thick
closed subscheme of the parameter space. -/
theorem closedThickeningHigher_isZero_iff (sq : IsPullback a b p i)
    (F : Sheaf V.smallEtaleTopology M) (d : ℕ) :
    IsZero (((pf p).rightDerived d).obj F) ↔
      IsZero (((pf b).rightDerived d).obj ((pb a).obj F)) := by
  let t := closedThickeningHigherIso i Λ p sq F d
  constructor
  · intro h
    exact ((pb i).map_isZero h).of_iso t.symm
  · intro h
    have : (pb i).Faithful := (closedThickeningSheafEquivalence i Λ).faithful_functor
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (pb i).map_injective
    exact (h.of_iso t).eq_of_src _ _

end DimensionGrowth.EndpointOrthogonality
