/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoProductCover
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtalePunctureCohomology
public import TauCeti.CategoryTheory.Sites.Over.Basic
public import TauCeti.CategoryTheory.Sites.CoversTop
public import TauCeti.CategoryTheory.Sites.Continuous

/-! Direct image from the small étale site localized at a cover. An
enumeration of its geometric sheets on an étale neighbourhood gives
a disjoint covering family on each test object over that neighbourhood. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} (A : Type*) [Category* A] (V : S.Etale)
local notation "J" => S.smallEtaleTopology

/-- Sections on a test U are sections on the base change V × U over V. -/
abbrev coverDirectImage := (Over.star V).sheafPushforwardContinuous A J (S.smallEtaleTopology.over V)

/-- Restriction to the localized site is left adjoint to the actual
direct image. No degree or splitting assumptions are needed. -/
def coverRestrictionAdjunction : S.smallEtaleTopology.overPullback A V ⊣ coverDirectImage A V :=
  (Over.forgetAdjStar V).sheafPushforwardContinuous (S.smallEtaleTopology.over V) J

variable {T : S.Etale} {I : Type} (sheet : I → (T ⟶ V))
local notation "pt" s:arg => Scheme.pointSmallEtale (geometricPoint s)
/-- Distinct sheets stay distinct in each geometric fibre. -/
def enumeratesCoverSheets : Prop :=
  ∀ (s : S) (y : (pt s).fiber.obj T), Function.Bijective (fun i ↦ (pt s).fiber.map (sheet i) y)

variable (X : Over T)

def coverSheetGraph (i : I) :
    (Over.map (sheet i)).obj X ⟶ (Over.star V).obj X.left :=
  Over.homMk (prod.lift (X.hom ≫ sheet i) (𝟙 X.left)) (by simp)

private theorem pointOnLeftGraph (Φ : GrothendieckTopology.Point.{0} (J)) {U V : S.Etale} (a : U ⟶ V)
    (w : Φ.fiber.obj (V ⨯ U)) (h : Φ.fiber.map a (Φ.fiber.map prod.snd w) = Φ.fiber.map prod.fst w) :
    Φ.fiber.map (prod.lift a (𝟙 U)) (Φ.fiber.map prod.snd w) = w := by
  apply (coverPointProduct Φ V U).injective
  rw [coverPointProduct_apply,coverPointProduct_apply]
  apply Prod.ext
  · change Φ.fiber.map prod.fst (Φ.fiber.map (prod.lift a (𝟙 U)) (Φ.fiber.map prod.snd w)) = _
    rw [← Functor.map_comp_apply,prod.lift_fst]
    exact h
  · change Φ.fiber.map prod.snd (Φ.fiber.map (prod.lift a (𝟙 U)) (Φ.fiber.map prod.snd w)) = _
    rw [← Functor.map_comp_apply,prod.lift_snd,Functor.map_id_apply]

private theorem liftToSheetGraph (Φ : GrothendieckTopology.Point.{0} (J)) (W : S.Etale) (h : W ⟶ T)
    (enum : ∀ y : Φ.fiber.obj T, Function.Surjective (fun i ↦ Φ.fiber.map (sheet i) y))
    (t : Φ.fiber.obj (V ⨯ W)) : ∃ (i : I) (x : Φ.fiber.obj W), Φ.fiber.map (prod.lift (h ≫ sheet i) (𝟙 W)) x = t := by
  let x : Φ.fiber.obj W := Φ.fiber.map (prod.snd : V ⨯ W ⟶ W) t
  let v : Φ.fiber.obj V := Φ.fiber.map (prod.fst : V ⨯ W ⟶ V) t
  obtain ⟨i,hi⟩ := enum (Φ.fiber.map h x) v
  exact ⟨i,x,pointOnLeftGraph Φ (h ≫ sheet i) t ((Φ.fiber.map_comp_apply h (sheet i) x).trans hi)⟩

private theorem leftGraphs_cover (W : S.Etale) (h : W ⟶ T) (enum : enumeratesCoverSheets V sheet) :
    Sieve.ofArrows (fun _ : I ↦ W) (fun i ↦ prod.lift (h ≫ sheet i) (𝟙 W)) ∈ (J) (V ⨯ W) := by
  have pts := Scheme.isConservative_pointSmallEtale (fun s : S ↦ geometricPoint s) (by
    ext s
    simp only [Set.mem_iUnion,Set.mem_range,Set.mem_univ,iff_true]
    exact ⟨s,default,geometricPoint_image s⟩)
  apply (pts.jointly_reflect_ofArrows_mem _).mpr
  rintro ⟨_,⟨s⟩⟩
  exact liftToSheetGraph V sheet (pt s) W h (fun y ↦ (enum s y).surjective)

/-- The graphs of all the sheets cover V × X, including over all
points of a disconnected test object. -/
theorem coverSheetGraph_cover (enum : enumeratesCoverSheets V sheet) :
    Sieve.ofArrows (fun i ↦ (Over.map (sheet i)).obj X) (coverSheetGraph V sheet X) ∈ (S.smallEtaleTopology.over V) ((Over.star V).obj X.left) :=
  (S.smallEtaleTopology.ofArrows_mem_over_iff _ _).mpr (leftGraphs_cover V sheet X.left X.hom enum)

/-- Two arrows over distinct sheets with the same image can only have
empty source. On a repeated sheet the graph is a monomorphism. -/
theorem coverSheetGraph_overlap (enum : enumeratesCoverSheets V sheet) {W : Over V}
    {i j : I} (a : W ⟶ (Over.map (sheet i)).obj X) (b : W ⟶ (Over.map (sheet j)).obj X)
    (h : a ≫ coverSheetGraph V sheet X i = b ≫ coverSheetGraph V sheet X j) :
    a.left = b.left ∧ (i = j ∨ IsEmpty W.left.left) := by
  let π := (prod.snd : V ⨯ X.left ⟶ X.left)
  have hsec (u : I) : (coverSheetGraph V sheet X u).left ≫ π = 𝟙 X.left := by simp [coverSheetGraph,π]
  have eq := congrArg (fun f ↦ (f : W ⟶ (Over.star V).obj X.left).left ≫ π) h
  change (a.left ≫ _) ≫ π = (b.left ≫ _) ≫ π at eq
  rw [Category.assoc,Category.assoc,hsec,hsec] at eq
  have eql : a.left = b.left := (Category.comp_id a.left).symm.trans (eq.trans (Category.comp_id b.left))
  refine ⟨eql, or_iff_not_imp_left.mpr (fun ne ↦ ⟨fun w ↦ ne ?_⟩)⟩
  let s : S := W.left.hom w
  let Φ : GrothendieckTopology.Point.{0} (J) := pt s
  obtain ⟨t,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective
    (geometricPoint s) (geometricPoint_image s) W.left ⟨w,rfl⟩
  have ai : (a.left ≫ X.hom) ≫ sheet i = W.hom := (Category.assoc ..).trans (Over.w a)
  have bj : (a.left ≫ X.hom) ≫ sheet j = W.hom := by
    rw [eql,Category.assoc]
    exact Over.w b
  apply (enum s (Φ.fiber.map (a.left ≫ X.hom) t)).injective
  exact ((Φ.fiber.map_comp_apply (a.left ≫ X.hom) (sheet i) t).symm.trans
    (congrArg (fun f ↦ Φ.fiber.map f t) (ai.trans bj.symm))).trans (Φ.fiber.map_comp_apply _ _ _)

variable (F : Sheaf (S.smallEtaleTopology.over V) A)

/-- Gluing on the disjoint sheets: for every object E, sections with
values tested by E can be prescribed independently on the graphs. -/
theorem coverSheetGraph_glue (enum : enumeratesCoverSheets V sheet) {E : A}
    (v : ∀ i, E ⟶ F.obj.obj (op ((Over.map (sheet i)).obj X))) :
    ∃! z : E ⟶ F.obj.obj (op ((Over.star V).obj X.left)),
      ∀ i, z ≫ F.obj.map (coverSheetGraph V sheet X i).op = v i := by
  refine F.property.existsUnique_amalgamation_ofArrows _ (coverSheetGraph_cover V sheet X enum) v ?_
  intro W i j a b h
  obtain ⟨eq,same|empty⟩ := coverSheetGraph_overlap V sheet X enum a b h
  · subst j
    rw [Over.OverMorphism.ext eq]
  · have bot : (⊥ : Sieve W) ∈ (S.smallEtaleTopology.over V) W := by
      rw [GrothendieckTopology.mem_over_iff,map_bot]
      exact not_not.mp (fun n ↦ empty.false ((bot_not_cover_iff W.left).mp n).some)
    exact (F.property E _ bot).isSeparatedFor.ext fun _ _ hf ↦ hf.elim

/-- Restrict direct-image sections to the specified sheet on the
splitting neighbourhood, naturally in all test objects over T. -/
def coverSheetProjection (i : I) : ((coverDirectImage A V).obj F).over T ⟶
    (S.smallEtaleTopology.overMapPullback A (sheet i)).obj F := by
  refine ⟨{ app := fun U ↦ F.obj.map (coverSheetGraph V sheet U.unop i).op
            naturality := ?_ }⟩
  intro U W f
  change F.obj.map ((Over.star V).map f.unop.left).op ≫ F.obj.map _ =
    F.obj.map _ ≫ F.obj.map ((Over.map (sheet i)).map f.unop).op
  rw [← F.obj.map_comp,← F.obj.map_comp,← op_comp,← op_comp]
  apply congrArg F.obj.map
  apply congrArg Quiver.Hom.op
  apply Over.OverMorphism.ext
  apply prod.hom_ext <;> simp [coverSheetGraph,Over.w_assoc]

variable [HasLimitsOfSize.{0,0} A]

theorem coverSheetGraph_isIso (enum : enumeratesCoverSheets V sheet) :
    IsIso (Pi.lift (fun i ↦ F.obj.map (coverSheetGraph V sheet X i).op)) := by
  let g := fun i ↦ F.obj.map (coverSheetGraph V sheet X i).op
  apply isIso_of_yoneda_map_bijective
  intro E
  constructor
  · intro a b h
    apply (coverSheetGraph_glue A V sheet X F enum (fun i ↦ a ≫ g i)).unique
    · intro i
      rfl
    · intro i
      have e := congrArg (fun f ↦ f ≫ Pi.π _ i) h.symm
      simpa only [Category.assoc,Pi.lift_comp_π] using e
  · intro t
    obtain ⟨z,hz,_⟩ := coverSheetGraph_glue A V sheet X F enum (fun i ↦ t ≫ Pi.π _ i)
    refine ⟨z,Pi.hom_ext _ _ fun i ↦ ?_⟩
    exact (Category.assoc ..).trans ((congrArg (z ≫ ·) (Pi.lift_comp_π g i)).trans (hz i))

/-- Over the splitting neighbourhood the actual direct image is the
product of the restrictions to all sheets. -/
def coverDirectImageOverSplit (enum : enumeratesCoverSheets V sheet) :
    ((coverDirectImage A V).obj F).over T ≅ ∏ᶜ fun i ↦ (S.smallEtaleTopology.overMapPullback A (sheet i)).obj F := by
  let D := fun i ↦ (S.smallEtaleTopology.overMapPullback A (sheet i)).obj F
  let q : ((coverDirectImage A V).obj F).over T ⟶ ∏ᶜ D := Pi.lift (fun i ↦ coverSheetProjection A V sheet F i)
  have h (U : (Over T)ᵒᵖ) : IsIso (q.hom.app U) := by
    let E := sheafToPresheaf (S.smallEtaleTopology.over T) A ⋙ (evaluation _ _).obj U
    have comp : IsIso (E.map q ≫ piComparison E D) := by
      rw [show E.map q ≫ piComparison E D = _ from map_lift_piComparison E D _ _]
      exact coverSheetGraph_isIso A V sheet U.unop F enum
    exact IsIso.of_isIso_comp_right (E.map q) (piComparison E D)
  have : IsIso ((sheafToPresheaf (S.smallEtaleTopology.over T) A).map q) := NatIso.isIso_of_isIso_app q.hom
  have : IsIso q := isIso_of_reflects_iso q (sheafToPresheaf (S.smallEtaleTopology.over T) A)
  exact asIso q

@[reassoc]
theorem coverDirectImageOverSplit_π (enum : enumeratesCoverSheets V sheet) (i : I) :
    (coverDirectImageOverSplit A V sheet F enum).hom ≫ Pi.π (fun j ↦ (S.smallEtaleTopology.overMapPullback A (sheet j)).obj F) i = coverSheetProjection A V sheet F i :=
  Pi.lift_comp_π _ _

omit [HasLimitsOfSize.{0,0} A] in
theorem coverSheetProjection_natural {G : Sheaf (S.smallEtaleTopology.over V) A} (f : F ⟶ G) (i : I) :
    (S.smallEtaleTopology.overPullback A T).map ((coverDirectImage A V).map f) ≫ coverSheetProjection A V sheet G i =
    coverSheetProjection A V sheet F i ≫ (S.smallEtaleTopology.overMapPullback A (sheet i)).map f := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact (f.hom.naturality (coverSheetGraph V sheet U.unop i).op).symm

theorem coverObject_coversTop (surj : Function.Surjective V.hom) : S.smallEtaleTopology.CoversTop (fun _ : Unit ↦ V) := by
  let t : IsTerminal (baseObject S) := IsTerminal.ofUniqueHom (fun U ↦ toBase U) (fun _ f ↦ eq_toBase f)
  apply (S.smallEtaleTopology.coversTop_iff_of_isTerminal _ t _).mpr
  apply (covering_iff _).mpr
  intro x
  obtain ⟨u,hu⟩ := surj x
  exact ⟨V,toBase V,u,⟨(),⟨𝟙 V⟩⟩,hu⟩

section AbelianCoefficients
attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify
local notation "Ab" => AddCommGrpCat.{0}

/-- A finite enumeration after a surjective étale base change implies
exactness on epimorphisms of arbitrary abelian sheaves on the cover. -/
theorem coverDirectImage_preservesEpi [Finite I] (surj : Function.Surjective T.hom)
    (enum : enumeratesCoverSheets V sheet) : (coverDirectImage Ab V).PreservesEpimorphisms where
  preserves {F G} f _ := by
    apply (((coverObject_coversTop T surj).jointlyReflectEpimorphisms_overPullback Ab).epi_iff _).mpr
    intro _
    let q := (S.smallEtaleTopology.overPullback Ab T).map ((coverDirectImage Ab V).map f)
    let a := coverDirectImageOverSplit Ab V sheet F enum
    let b := coverDirectImageOverSplit Ab V sheet G enum
    let r := fun i ↦ (S.smallEtaleTopology.overMapPullback Ab (sheet i)).map f
    have hr (i : I) : Epi (r i) := by
      have : (S.smallEtaleTopology.overMapPullback Ab (sheet i)).IsLeftAdjoint :=
        ((Over.mapPullbackAdj (sheet i)).sheafPushforwardContinuous (S.smallEtaleTopology.over T) (S.smallEtaleTopology.over V)).isLeftAdjoint
      exact inferInstanceAs (Epi ((S.smallEtaleTopology.overMapPullback Ab (sheet i)).map f))
    let := Fintype.ofFinite I
    have : HasFiniteBiproducts (Sheaf (S.smallEtaleTopology.over T) Ab) := HasFiniteBiproducts.of_hasFiniteProducts
    have : Epi (Limits.Pi.map r) := Limits.Pi.map_epi r
    have : Epi a.hom := inferInstance
    have : Epi b.inv := inferInstance
    have square : q ≫ b.hom = a.hom ≫ Limits.Pi.map r := by
      apply Pi.hom_ext
      intro i
      rw [Category.assoc,coverDirectImageOverSplit_π,Category.assoc,Pi.map_π,← Category.assoc,coverDirectImageOverSplit_π]
      exact coverSheetProjection_natural Ab V sheet F f i
    have eq := (Iso.eq_comp_inv b).mpr square
    change Epi q
    rw [eq]
    infer_instance

/-- Finite direct image on the localized site is exact on abelian sheaves. -/
theorem coverDirectImage_preservesFiniteColimits [Finite I] (surj : Function.Surjective T.hom)
    (enum : enumeratesCoverSheets V sheet) : PreservesFiniteColimits (coverDirectImage Ab V) := by
  have := coverDirectImage_preservesEpi V sheet surj enum
  have : (coverDirectImage Ab V).PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end AbelianCoefficients
end DimensionGrowth.EtaleCompactSections
