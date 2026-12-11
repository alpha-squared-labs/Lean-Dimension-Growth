/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisCover
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Unramified.LocalStructure

/-! On the small étale site of a field, the residue spectra of every test
object are disjoint open subschemes. This allows one to lift a section
of a quotient by units separately over each actual residue field. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleField

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] (U : (Spec (.of K)).Etale)

-- Two special cases of TauCeti 76161b5b, LocallyQuasiFinite and ResidueField.
theorem etaleQuasiFinite {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] : LocallyQuasiFinite f := by
  rw [locallyQuasiFinite_iff]
  intro U hU V hV e
  have := (inferInstance : FormallyUnramified f).formallyUnramified_appLE hU hV e
  have := (inferInstance : LocallyOfFiniteType f).finiteType_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  exact RingHom.quasiFinite_algebraMap.mpr inferInstance

private theorem fieldResidueIso (s : Spec (.of K)) : IsIso ((Spec (.of K)).fromSpecResidueField s) := by
  have := s.isPrime
  have h : (Ideal.algEquivResidueFieldOfField s.asIdeal).toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap (CommRingCat.of K) s.asIdeal.ResidueField) := by
    ext a; simp [Ideal.algEquivResidueFieldOfField_apply]
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← h]
  infer_instance

/-- Any étale scheme over a field is discrete, even without quasi-compactness. -/
theorem fieldEtale_discrete : DiscreteTopology U.left := by
  have : Etale U.hom := U.prop
  have := etaleQuasiFinite U.hom
  apply isDiscrete_univ_iff.mp
  have h := U.hom.isDiscrete_preimage_singleton (default : Spec (.of K))
  have e : U.hom ⁻¹' {(default : Spec (.of K))} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact Subsingleton.elim (α := Spec (.of K)) (U.hom y) default
  exact e ▸ h

/-- Each residue spectrum is an open immersion, with its original residue
field and the original map to the base field. -/
theorem fieldEtale_residue_open (x : U.left) : IsOpenImmersion (U.left.fromSpecResidueField x) := by
  let S := Spec (.of K)
  let v := U.left.fromSpecResidueField x
  let g := U.hom.residueFieldMap x
  let k := S.residueField (U.hom x)
  let L := U.left.residueField x
  let s := S.fromSpecResidueField (U.hom x)
  have : Etale U.hom := U.prop
  have : IsIso s := fieldResidueIso (U.hom x)
  have : DiscreteTopology U.left := fieldEtale_discrete U
  have : IsClosedImmersion v := isClosed_singleton_iff_isClosedImmersion.mp isClosed_singleton
  have eq : Spec.map g ≫ s = v ≫ U.hom := U.hom.SpecMap_residueFieldMap_fromSpecResidueField x
  have : LocallyOfFiniteType (Spec.map g ≫ s) := eq ▸ inferInstance
  have : LocallyOfFiniteType (Spec.map g) := locallyOfFiniteType_of_comp _ s
  let : Algebra k L := g.hom.toAlgebra
  have ft : Algebra.FiniteType k L :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (inferInstance : LocallyOfFiniteType (Spec.map g))
  have sep : Algebra.IsSeparable k L :=
    FormallyUnramified.instIsSeparableCarrierResidueFieldCoeContinuousMapCarrierCarrierCommRingCatHomTopCatBaseOfLocallyOfFiniteType U.hom x
  have et : Etale (Spec.map g) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (Algebra.Etale.of_isSeparable k L)
  have : Etale (v ≫ U.hom) := eq ▸ inferInstanceAs (Etale (Spec.map g ≫ s))
  have : Etale v := Etale.of_comp v U.hom
  exact IsOpenImmersion.of_flat_of_mono v

open EtaleCompactSections Opposite
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{0}
local notation "S" => Spec (.of K)
local notation "J" => (S).smallEtaleTopology

/-- Sections of an abelian étale sheaf on an arbitrary étale K-scheme
are given independently by their restrictions to its residue spectra. -/
theorem fieldEtale_amalgamate (F : Sheaf (J) Ab) :
    letI opn (x : U.left) := fieldEtale_residue_open U x
    let V (x : U.left) := Scheme.Etale.mk (U.left.fromSpecResidueField x ≫ U.hom)
    let a (x : U.left) : V x ⟶ U := MorphismProperty.Over.homMk (U.left.fromSpecResidueField x)
    ∀ u : ∀ x, F.obj.obj (op (V x)), ∃! v : F.obj.obj (op U), ∀ x, F.obj.map (a x).op v = u x := by
  intro V a u
  let P := F.obj ⋙ forget Ab
  have covers : Sieve.ofArrows V a ∈ (J) U := by
    apply (covering_iff _).mpr
    intro x
    exact ⟨V x,a x,(default : Spec (U.left.residueField x)),Sieve.ofArrows_mk _ _ x,
      U.left.fromSpecResidueField_apply ..⟩
  let sh := (isSheaf_iff_isSheaf_of_type J P).mp ((sheafCompose J (forget Ab)).obj F).property
  apply (Presieve.isSheafFor_arrows_iff P a).mp (sh.isSheafFor _ covers) u
  intro x y W i k eq
  by_cases e : x = y
  · subst y
    have hv : i = k := by
      apply (Scheme.Etale.forget _ ⋙ Over.forget _).map_injective
      exact (cancel_mono (U.left.fromSpecResidueField x)).mp
        (congrArg (fun t : W ⟶ U ↦ t.left) eq)
    rw [hv]
  · have empty : IsEmpty W.left := ⟨fun t ↦ e <| by
      have same := congrArg (fun v : W ⟶ U ↦ v.left t) eq
      change (i.left ≫ U.left.fromSpecResidueField x) t = (k.left ≫ U.left.fromSpecResidueField y) t at same
      exact (U.left.fromSpecResidueField_apply x (i.left t)).symm.trans
        (same.trans (U.left.fromSpecResidueField_apply y (k.left t)))⟩
    apply F.isSeparated W ⊥ _ _ _ (fun _ _ h ↦ h.elim)
    exact not_not.mp fun h ↦ empty.false ((bot_not_cover_iff W).mp h).some

/-- Surjectivity on spectra of fields implies sectionwise surjectivity
on the entire small étale site of a field. -/
theorem fieldEtale_section_surjective {F G : Sheaf (J) Ab} (q : F ⟶ G)
    (fields : ∀ (L : Type) [Field L] (v : Spec (.of L) ⟶ S) [Etale v],
      Function.Surjective (q.hom.app (op (Scheme.Etale.mk v)))) :
    Function.Surjective (q.hom.app (op U)) := by
  let opn (x : U.left) := fieldEtale_residue_open U x
  let V (x : U.left) := Scheme.Etale.mk (U.left.fromSpecResidueField x ≫ U.hom)
  let a (x : U.left) : V x ⟶ U := MorphismProperty.Over.homMk (U.left.fromSpecResidueField x)
  intro z
  choose u hu using fun x : U.left ↦ fields (U.left.residueField x)
    (U.left.fromSpecResidueField x ≫ U.hom) (G.obj.map (a x).op z)
  obtain ⟨v,hv,_⟩ := fieldEtale_amalgamate U F u
  refine ⟨v,?_⟩
  apply (fieldEtale_amalgamate U G (fun x ↦ G.obj.map (a x).op z)).unique _ (fun _ ↦ rfl)
  intro x
  exact (q.hom.naturality_apply (a x).op v).symm.trans ((congrArg (q.hom.app _) (hv x)).trans (hu x))

end DimensionGrowth.EtaleField
