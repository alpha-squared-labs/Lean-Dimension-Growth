/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperSumCohomology

/-! If the germs of each section on an affine étale test scheme are
supported on finitely many chosen closed points, the germ morphism
factors through their actual sheaf coproduct. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] etaleAbelianCoproduct
section AffineComparison
variable {X : Scheme.{0}} {ι : Type}
local notation "Ab" => AddCommGrpCat.{0}
local notation "J" => X.smallEtaleTopology
local notation "u" => Scheme.AffineEtale.Spec X
local notation "R" => (u).sheafPushforwardContinuous Ab (Scheme.AffineEtale.topology X) J
variable (F C : Sheaf X.smallEtaleTopology AddCommGrpCat.{0}) (D : ι → Sheaf X.smallEtaleTopology AddCommGrpCat.{0})
  (pr : ∀ i, C ⟶ D i) (a : ∀ i, F ⟶ D i)

theorem affineSpecIsAffine (V : X.AffineEtale) : IsAffine ((u).obj V).left :=
  inferInstanceAs (IsAffine (Spec V.left.unop))

variable (existsLift : ∀ (U : X.Etale), IsAffine U.left → ∀ z : F.obj.obj (op U),
  ∃ t : C.obj.obj (op U), ∀ i, (pr i).hom.app (op U) t = (a i).hom.app (op U) z)
  (inj : ∀ (U : X.Etale), IsAffine U.left → Function.Injective
    (fun t : C.obj.obj (op U) ↦ fun i ↦ (pr i).hom.app (op U) t))

def affineLift (V : X.AffineEtale) (z : F.obj.obj (op ((u).obj V))) :=
  (existsLift _ (affineSpecIsAffine V) z).choose

include existsLift in
theorem affineLift_spec (V : X.AffineEtale) (z : F.obj.obj (op ((u).obj V))) (i : ι) :
    (pr i).hom.app _ (affineLift F C D pr a existsLift V z) = (a i).hom.app _ z :=
  (existsLift _ (affineSpecIsAffine V) z).choose_spec i

include inj in
def affineComparison : (R).obj F ⟶ (R).obj C where
  hom :=
    { app V := AddCommGrpCat.ofHom
        { toFun := affineLift F C D pr a existsLift V.unop
          map_zero' := by
            apply inj _ (affineSpecIsAffine V.unop)
            funext i
            exact (affineLift_spec F C D pr a existsLift _ _ i).trans ((map_zero _).trans (map_zero _).symm)
          map_add' x y := by
            apply inj _ (affineSpecIsAffine V.unop)
            funext i
            change (pr i).hom.app _ (affineLift F C D pr a existsLift _ (x + y)) =
              (pr i).hom.app _ (_ + _)
            rw [affineLift_spec,map_add,map_add,affineLift_spec,affineLift_spec] }
      naturality := by
        intro V W g
        apply AddCommGrpCat.hom_ext
        ext z
        let h := ((u).map g.unop).op
        apply inj _ (affineSpecIsAffine W.unop)
        funext i
        change (pr i).hom.app _ (affineLift F C D pr a existsLift _ (F.obj.map h z)) =
          (pr i).hom.app _ (C.obj.map h (affineLift F C D pr a existsLift _ z))
        rw [affineLift_spec, (pr i).hom.naturality_apply, affineLift_spec, (a i).hom.naturality_apply] }

def affineComparisonLift : F ⟶ C :=
  (R).preimage (affineComparison F C D pr a existsLift inj)

theorem affineComparisonLift_eq (i : ι) : affineComparisonLift F C D pr a existsLift inj ≫ pr i = a i := by
  apply (R).map_injective
  rw [Functor.map_comp]
  change (R).map ((R).preimage _) ≫ _ = _
  rw [Functor.map_preimage]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.hom_ext
  ext z
  exact affineLift_spec F C D pr a existsLift V.unop z i
end AffineComparison

variable {X : Scheme.{0}} {ι Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : ι → (Spec (.of Ω) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
  (distinct : Function.Injective fun i ↦ p i (default : Spec (.of Ω)))
local notation "Ab" => AddCommGrpCat.{0}
local notation "J" => X.smallEtaleTopology
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{0})
local notation "P" i:arg => Scheme.pointSmallEtale (p i)
local notation "stalkGroups" => fun i : ι ↦ ((P i).sheafFiber (A := Ab)).obj F
local notation "D" => fun i : ι ↦ (P i).skyscraperSheaf ((stalkGroups) i)
local notation "C" => ∐ (D)
/-- The adjunction germ map with its skyscraper codomain explicit. -/
def closedGermComponent (i : ι) : F ⟶ (D) i := ((P i).skyscraperSheafAdjunction (A := Ab)).unit.app F

local notation "a" i:arg => closedGermComponent p F i
local notation "π" i:arg => skyscraperCoordinate p (stalkGroups) i

/-- Finite support in the abelian group of sections of each skyscraper,
including all lifts to the given affine étale test object. -/
def AffineFiniteGerms : Prop :=
  ∀ (U : X.Etale), IsAffine U.left → ∀ s : F.obj.obj (op U),
    ∃ t : Finset ι, ∀ i ∉ t, (a i).hom.app (op U) s = 0

variable (bounded : AffineFiniteGerms p F)
include distinct bounded in
/-- The germ map valued in the sheaf coproduct, constructed by the
equivalence with the affine étale site. -/
def finiteGermComparison : F ⟶ C :=
  affineComparisonLift F (C) (D) (fun i ↦ π i) (fun i ↦ a i)
    (fun U h z ↦ by
      obtain ⟨s,hs⟩ := bounded U h z
      exact skyscraperSection_of_finiteCoordinates p (stalkGroups) U _ s hs)
    (fun U h ↦ by
      let : IsAffine U.left := h
      exact skyscraperCoordinates_injective p (stalkGroups) distinct U)

theorem finiteGermComparison_coordinate (i : ι) :
    finiteGermComparison p distinct F bounded ≫ π i = a i :=
  affineComparisonLift_eq _ _ _ _ _ _ _ i

/-- Composition with the coproduct-to-product map recovers all ordinary
germs as a single morphism. -/
theorem finiteGermComparison_to_product :
    finiteGermComparison p distinct F bounded ≫ Pi.lift (fun i ↦ π i) =
      Pi.lift (fun i ↦ a i) := by
  apply Pi.hom_ext
  intro i
  simpa using finiteGermComparison_coordinate p distinct F bounded i

include distinct in
private theorem skyProjection_iso_at (i : ι) :
    IsIso ((P i).sheafFiber.map (π i)) := by
  classical
  let G := (P i).sheafFiber (A := Ab)
  refine ⟨⟨G.map (Sigma.ι (D) i),?_,?_⟩⟩
  · apply (isColimitOfPreserves G (coproductIsCoproduct (D))).hom_ext
    rintro ⟨j⟩
    change G.map (Sigma.ι (D) j) ≫ G.map (π i) ≫ G.map (Sigma.ι (D) i) = G.map (Sigma.ι (D) j) ≫ 𝟙 _
    by_cases h : j = i
    · subst j
      rw [← Category.assoc, ← G.map_comp, coordinate_ι_self, G.map_id, Category.id_comp, Category.comp_id]
    · apply (closedPoint_skyscraper_off (p j) ((stalkGroups) j) (p i) ?_).eq_of_src
      rintro ⟨v,hv⟩
      obtain rfl := Subsingleton.elim v default
      exact h (distinct hv)
  · rw [← G.map_comp, coordinate_ι_self, G.map_id]

private theorem germs_sum_iso_at (i : ι) :
    IsIso ((P i).sheafFiber.map (finiteGermComparison p distinct F bounded)) := by
  let G := (P i).sheafFiber (A := Ab)
  have := closedPoint_skyscraper_counit_isIso (p i) ((stalkGroups) i)
  have isoUnit : IsIso (G.map (a i)) := by
    change IsIso ((P i).sheafFiber.map ((P i).skyscraperSheafAdjunction.unit.app F))
    rw [IsIso.eq_inv_of_inv_hom_id ((P i).skyscraperSheafAdjunction.left_triangle_components F)]
    infer_instance
  have := skyProjection_iso_at p distinct F i
  have : IsIso (G.map (finiteGermComparison p distinct F bounded) ≫ G.map (π i)) := by
    rw [← G.map_comp,finiteGermComparison_coordinate]
    exact isoUnit
  exact IsIso.of_isIso_comp_right _ (G.map (π i))

private theorem germs_sum_zero_off {L : Type} [Field L] [IsSepClosed L] (q : Spec (.of L) ⟶ X)
    (outside : ∀ i, q default ∉ Set.range (p i)) : IsZero ((Scheme.pointSmallEtale q).sheafFiber.obj (C)) := by
  let G := (Scheme.pointSmallEtale q).sheafFiber (A := Ab)
  rw [IsZero.iff_id_eq_zero]
  apply (isColimitOfPreserves G (coproductIsCoproduct (D))).hom_ext
  rintro ⟨i⟩
  exact (closedPoint_skyscraper_off (p i) ((stalkGroups) i) q (outside i)).eq_of_src _ _

private structure GermPoint (X : Scheme.{0}) where
  K : Type
  [field : Field K]
  [sep : IsSepClosed K]
  point : Spec (.of K) ⟶ X

attribute [local instance] GermPoint.field GermPoint.sep

/-- The finite-support germ morphism is an isomorphism when no further
geometric stalks occur. Its closed-point identifications are the actual
germ maps and their counits. -/
theorem finiteGermComparison_isIso
    (supported : ∀ x : X, (∀ i, x ≠ p i default) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) :
    IsIso (finiteGermComparison p distinct F bounded) := by
  let m := finiteGermComparison p distinct F bounded
  let Good := {z : GermPoint X // IsIso ((Scheme.pointSmallEtale z.point).sheafFiber.map m)}
  let q (b : Good) := b.val.point
  have cover : ⋃ b, Set.range (q b) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases found : ∃ i, p i default = x
    · obtain ⟨i,rfl⟩ := found
      let z : GermPoint X := { K := Ω, point := p i }
      let b : Good := ⟨z,germs_sum_iso_at p distinct F bounded i⟩
      exact Set.mem_iUnion.mpr ⟨b,(default : Spec (.of Ω)),rfl⟩
    · have outside (i : ι) : x ≠ p i default := fun h ↦ found ⟨i,h.symm⟩
      let z : GermPoint X := { K := SeparableClosure (X.residueField x), point := geometricPoint x }
      have zero := germs_sum_zero_off p F (geometricPoint x) (fun i ↦ by
        rintro ⟨w,hw⟩
        obtain rfl := Subsingleton.elim w default
        exact outside i ((geometricPoint_image x).symm.trans hw.symm))
      let b : Good := ⟨z,(supported x outside).isIso zero _⟩
      exact Set.mem_iUnion.mpr ⟨b,default,geometricPoint_image x⟩
  apply (((Scheme.isConservative_pointSmallEtale q cover).jointlyReflectIsomorphisms Ab).isIso_iff _).mpr
  rintro ⟨_,⟨b⟩⟩
  exact b.property

/-- The closed-stalk decomposition on the original small étale site. -/
def finiteGermIso
    (supported : ∀ x : X, (∀ i, x ≠ p i default) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) : F ≅ C :=
  have := finiteGermComparison_isIso p distinct F bounded supported
  asIso (finiteGermComparison p distinct F bounded)

include distinct bounded in
/-- Vanishing of H¹ for the sheaf itself, with an arbitrary (possibly
infinite) closed-point support and arbitrary stalk groups. -/
theorem finiteGerms_H1_subsingleton [CompactSpace X] [QuasiSeparatedSpace X]
    (supported : ∀ x : X, (∀ i, x ≠ p i default) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) :
    Subsingleton (Sheaf.H.{0} F 1) := by
  exact H1_vanishes_of_skyscraperSumIso p (stalkGroups) distinct (finiteGermIso p distinct F bounded supported)

end DimensionGrowth.EtaleCompactSections
