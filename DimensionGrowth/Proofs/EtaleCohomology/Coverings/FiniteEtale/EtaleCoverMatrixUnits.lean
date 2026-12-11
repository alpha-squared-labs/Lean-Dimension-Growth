/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverHomSections
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleClopenSections
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-! Matrix units for finite-cover permutation sheaves. The indicator of
the graph is a genuine section on the small étale site, and its value
at a geometric point tests equality of the geometric lifts. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections
open ArtinSchreierTwist EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} (R : Type) [CommRing R]
local notation "J" => S.smallEtaleTopology
variable {U V Z : S.Etale}
local notation "P" X:arg => coverPermutationSheaf R X

/-- Generator corresponding to an actual section of the represented cover. -/
def coverBasisSection (f : U ⟶ V) : (P V).obj.obj (op U) :=
  (toSheafify J ((freeSections R S).obj V)).app (op U) (ModuleCat.freeMk (shrinkYonedaObjObjEquiv.{0}.symm f))

theorem coverBasisSection_restrict {T : S.Etale} (f : U ⟶ V) (t : T ⟶ U) :
    (P V).obj.map t.op (coverBasisSection R f) = coverBasisSection R (t ≫ f) := by
  unfold coverBasisSection
  rw [← (toSheafify J _).naturality_apply]
  change (toSheafify J ((freeSections R S).obj V)).app (op T) ((ModuleCat.free R).map ((shrinkYoneda.{0}.obj V).map t.op) (ModuleCat.freeMk _)) = _
  rw [ModuleCat.free_map_apply]
  exact congrArg (fun s ↦ (toSheafify J ((freeSections R S).obj V)).app (op T) (ModuleCat.freeMk s))
    (shrinkYoneda_obj_map_shrinkYonedaObjObjEquiv_symm.{0} t.op f)

variable (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology)
def permutationFibre (V : S.Etale) :
    Φ.sheafFiber.obj (P V) ≅ (ModuleCat.free R).obj (Φ.fiber.obj V) :=
  (Φ.presheafToSheafCompSheafFiberIso _).app _ ≪≫ (freeFibre R S Φ).app V

def coverBasisGerm (V : S.Etale) (v : Φ.fiber.obj V) : ↑((Φ.sheafFiber (A := ModuleCat.{0} R)).obj (P V)) :=
  Φ.toPresheafFiber V v (P V).obj (coverBasisSection R (𝟙 V))

theorem coverBasisSection_germ (f : U ⟶ V) (x : Φ.fiber.obj U) :
    Φ.toPresheafFiber U x (P V).obj (coverBasisSection R f) = coverBasisGerm R Φ V (Φ.fiber.map f x) := by
  let z := coverBasisSection R (𝟙 V)
  have restrict : (P V).obj.map f.op z = coverBasisSection R f := by
    rw [coverBasisSection_restrict,Category.comp_id]
  exact (congrArg (Φ.toPresheafFiber U x (P V).obj) restrict.symm).trans
    (ConcreteCategory.congr_hom (Φ.toPresheafFiber_w f x (P V).obj) z)

theorem permutationFibre_basis (v : Φ.fiber.obj V) :
    (permutationFibre R Φ V).hom (coverBasisGerm R Φ V v) = ModuleCat.freeMk v := by
  let B := (freeSections R S).obj V
  let y := ModuleCat.freeMk (R := R) ((shrinkYonedaObjObjEquiv.{0} (X := V) (Y := op V)).symm (𝟙 V))
  have n := Φ.toPresheafFiber_naturality_apply (toSheafify J B) V v y
  change (Φ.presheafFiber.map (toSheafify J B)) (basisGerm R Φ V v) = coverBasisGerm R Φ V v at n
  change (freeFibre R S Φ).hom.app V ((Φ.presheafToSheafCompSheafFiberIso _).hom.app B _) = _
  rw [← n]
  have e := Iso.inv_hom_id_apply ((Φ.presheafToSheafCompSheafFiberIso _).app B) (basisGerm R Φ V v)
  exact (congrArg ((freeFibre R S Φ).hom.app V) e).trans (freeFibre_basisGerm R Φ V v)

def coverPointProduct (U V : S.Etale) : Φ.fiber.obj (U ⨯ V) ≃ (Φ.fiber.obj U × Φ.fiber.obj V) :=
  ((PreservesLimitPair.iso Φ.fiber U V) ≪≫ Types.binaryProductIso _ _).toEquiv

theorem coverPointProduct_apply (U V : S.Etale) (w : Φ.fiber.obj (U ⨯ V)) :
    coverPointProduct Φ U V w = (Φ.fiber.map prod.fst w,Φ.fiber.map prod.snd w) := by
  apply Prod.ext
  · exact ConcreteCategory.congr_hom ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Types.binaryProductIso_hom_comp_fst _ _)).trans (prodComparison_fst ..))) w
  · exact ConcreteCategory.congr_hom ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Types.binaryProductIso_hom_comp_snd _ _)).trans (prodComparison_snd ..))) w

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ S)
local notation "pt" => Scheme.pointSmallEtale p

/-- At a geometric point, restricting a section to a chosen clopen
piece computes its germ by the retained or zero value on that piece. -/
theorem clopenSection_germ (F : ModSheaf S R) (L : Set U.left) (cl : IsClopen L)
    (z u : F.obj.obj (op U))
    (pick : ∀ {W : S.Etale} (f : W ⟶ U),
      ((∀ x, f.left x ∈ L) → F.obj.map f.op u = F.obj.map f.op z) ∧
      ((∀ x, f.left x ∉ L) → F.obj.map f.op u = 0))
    (x : (pt).fiber.obj U) : (pt).toPresheafFiber U x F.obj u =
      if x.left (default : Spec (.of Ω)) ∈ L then (pt).toPresheafFiber U x F.obj z else 0 := by
  have restrict (T : U.left.Opens) (h : x.left (default : Spec (.of Ω)) ∈ T) :
      let i : Scheme.Etale.mk (T.ι ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk T.ι
      ∃ y : (pt).fiber.obj (Scheme.Etale.mk (T.ι ≫ U.hom)), (pt).fiber.map i y = x := by
    have mem : x.left (default : Spec (.of Ω)) ∈ Set.range T.ι := ⟨⟨_,h⟩,rfl⟩
    let v := liftPointToOpen T.ι x.left mem
    have ev : v ≫ T.ι = x.left := liftPointToOpen_fac T.ι x.left mem
    refine ⟨Over.homMk v (by change v ≫ T.ι ≫ U.hom = p; rw [← Category.assoc,ev]; exact Over.w x),?_⟩
    exact Over.OverMorphism.ext ev
  by_cases h : x.left (default : Spec (.of Ω)) ∈ L
  · rw [ite_eq_left h]
    let T : U.left.Opens := ⟨L,cl.isOpen⟩
    let i : Scheme.Etale.mk (T.ι ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk T.ι
    obtain ⟨y,hy⟩ := restrict T h
    rw [← hy]
    have fac := (pt).toPresheafFiber_w i y F.obj
    exact (ConcreteCategory.congr_hom fac u).symm.trans ((congrArg
      ((pt).toPresheafFiber _ y F.obj) ((pick i).1 fun a ↦ a.property)).trans (ConcreteCategory.congr_hom fac z))
  · rw [ite_eq_right h]
    let T : U.left.Opens := ⟨Lᶜ,cl.isClosed.isOpen_compl⟩
    let i : Scheme.Etale.mk (T.ι ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk T.ι
    obtain ⟨y,hy⟩ := restrict T h
    rw [← hy]
    exact (ConcreteCategory.congr_hom ((pt).toPresheafFiber_w i y F.obj) u).symm.trans
      ((congrArg ((pt).toPresheafFiber _ y F.obj) ((pick i).2 fun a ↦ a.property)).trans (map_zero _))

/-- On a geometric point of U × V the graph of a : U → V tests equality
of the two *geometric lifts*, including their residue-field maps. -/
theorem coverGraph_geometricPoint (a : U ⟶ V) (w : (pt).fiber.obj (U ⨯ V)) :
    w.left (default : Spec (.of Ω)) ∈ Set.range (prod.lift (𝟙 U) a).left ↔
      (pt).fiber.map (prod.snd : U ⨯ V ⟶ V) w = (pt).fiber.map a ((pt).fiber.map prod.fst w) := by
  let g := prod.lift (𝟙 U) a
  let π := (prod.fst : U ⨯ V ⟶ U).left
  have right : g.left ≫ π = 𝟙 U.left := congrArg (fun f : U ⟶ U ↦ f.left) (prod.lift_fst (𝟙 U) a)
  have : Mono g.left := ⟨fun f h eq ↦ by simpa only [Category.assoc,right,Category.comp_id] using congrArg (· ≫ π) eq⟩
  have : IsOpenImmersion g.left := IsOpenImmersion.of_flat_of_mono _
  constructor
  · intro h
    let v := liftPointToOpen g.left w.left h
    have ev : v ≫ g.left = w.left := liftPointToOpen_fac g.left w.left h
    apply Over.OverMorphism.ext
    change w.left ≫ (prod.snd : U ⨯ V ⟶ V).left = (w.left ≫ π) ≫ a.left
    have ha : g.left ≫ (prod.snd : U ⨯ V ⟶ V).left = a.left :=
      congrArg (fun f : U ⟶ V ↦ f.left) (prod.lift_snd (𝟙 U) a)
    rw [← ev,Category.assoc v g.left (prod.snd : U ⨯ V ⟶ V).left,ha,Category.assoc v g.left π,right,Category.comp_id]
  · intro h
    let y := (pt).fiber.map (prod.fst : U ⨯ V ⟶ U) w
    have e : (pt).fiber.map g y = w := by
      apply (coverPointProduct (pt) U V).injective
      rw [coverPointProduct_apply,coverPointProduct_apply]
      apply Prod.ext
      · change (pt).fiber.map prod.fst ((pt).fiber.map g y) = y
        rw [← Functor.map_comp_apply,prod.lift_fst,Functor.map_id_apply]
      · change (pt).fiber.map (prod.snd : U ⨯ V ⟶ V) ((pt).fiber.map g y) = (pt).fiber.map prod.snd w
        rw [← Functor.map_comp_apply,prod.lift_snd]
        exact h.symm
    exact ⟨y.left (default : Spec (.of Ω)),congrArg (fun q : (pt).fiber.obj (U ⨯ V) ↦ q.left (default : Spec (.of Ω))) e⟩


variable (V Z : S.Etale) [IsFinite V.hom]
local notation "A" => V ⨯ Z
local notation "a" => (prod.fst : A ⟶ V)
local notation "b" => (prod.snd : A ⟶ Z)
local notation "Y₀" => A ⨯ V
local notation "π" => (prod.fst : Y₀ ⟶ A)
local notation "ν" => (prod.snd : Y₀ ⟶ V)
local notation "closedGraph" => Set.range (prod.lift (𝟙 A) a).left
local notation "row" => coverBasisSection R (π ≫ b)
local notation "H" => linearHomSheaf (P V) (P Z)

/-- The label z on the graph of v and zero on its open complement. -/
def matrixEntrySection : (P Z).obj.obj (op Y₀) :=
  (exists_clopenSection (P Z) closedGraph (coverGraph_isClopen A V a) row).choose

/-- The generator indexed by the pair (v,z) acts on the v column
by the basis vector z. -/
def coverMatrixMap : P A ⟶ H := by
  let cell :=  (coverHomSectionEquiv A V (P Z)).symm (matrixEntrySection R V Z)
  exact ⟨sheafifyLift J (freeCoverSectionMap A (H).obj cell) (H).property⟩

theorem coverMatrixMap_generator :
    (coverMatrixMap R V Z).hom.app (op A) (coverBasisSection R (𝟙 A)) =
      (coverHomSectionEquiv A V (P Z)).symm (matrixEntrySection R V Z) := by
  let x := (coverHomSectionEquiv A V (P Z)).symm (matrixEntrySection R V Z)
  let t := freeCoverSectionMap A (H).obj x
  let i := (shrinkYonedaObjObjEquiv.{0} (X := A) (Y := op A)).symm (𝟙 A)
  have h := congr_app (toSheafify_sheafifyLift J t (H).property) (op A)
  refine (ConcreteCategory.congr_hom h (ModuleCat.freeMk i)).trans ?_
  change ModuleCat.freeDesc (M := (H).obj.obj (op A)) _ (ModuleCat.freeMk i) = x
  rw [ModuleCat.freeDesc_apply]
  change (H).obj.map (shrinkYonedaObjObjEquiv.{0} i).op x = x
  rw [show shrinkYonedaObjObjEquiv.{0} i = 𝟙 A from shrinkYonedaObjObjEquiv.{0}.apply_symm_apply _]
  exact ConcreteCategory.congr_hom ((H).obj.map_id (op A)) x

/-- Fibrewise the global map gives the actual matrix units. -/
theorem coverMatrixMap_entry (y : (pt).fiber.obj A) (v : (pt).fiber.obj V) :
    fibreHomMap (P V) (P Z) (pt) ((pt).sheafFiber.map (coverMatrixMap R V Z) (coverBasisGerm R (pt) A y))
      (coverBasisGerm R (pt) V v) =
        if v = (pt).fiber.map a y then coverBasisGerm R (pt) Z ((pt).fiber.map b y) else 0 := by
  let f := coverMatrixMap R V Z
  let l := (coverHomSectionEquiv A V (P Z)).symm (matrixEntrySection R V Z)
  let q := sectionsEquiv (P V) (P Z) A l
  let w := (coverPointProduct (pt) A V).symm (y,v)
  have xy := (coverPointProduct_apply (pt) A V w).symm.trans ((coverPointProduct (pt) A V).apply_symm_apply (y,v))
  have first := congrArg Prod.fst xy
  have second := congrArg Prod.snd xy
  change (pt).fiber.map π w = y at first
  change (pt).fiber.map ν w = v at second
  let r : ((pt).over y).fiber.obj (Over.mk π) :=
    ⟨w,(FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).mpr first⟩
  have ef : (pt).sheafFiber.map f (coverBasisGerm R (pt) A y) = (pt).toPresheafFiber A y (H).obj l :=
    ((pt).toPresheafFiber_naturality_apply f.hom A y _).trans
      (congrArg ((pt).toPresheafFiber A y (H).obj) (coverMatrixMap_generator R V Z))
  have nv : (pt).toPresheafFiber Y₀ w (P V).obj (coverBasisSection R ν) = coverBasisGerm R (pt) V v :=
    (coverBasisSection_germ R (pt) ν w).trans (congrArg (coverBasisGerm R (pt) V) second)
  have atW := ConcreteCategory.congr_hom (mapOnFibre_germ (P V) (P Z) (pt) y q (Over.mk π) r)
    (coverBasisSection R ν)
  have hat : q.hom.app (op (Over.mk π)) (coverBasisSection R ν) = matrixEntrySection R V Z :=
    (coverHomSectionEquiv A V (P Z)).apply_symm_apply _
  have eg := clopenSection_germ R p (P Z) closedGraph (coverGraph_isClopen A V a) row
    (matrixEntrySection R V Z) (exists_clopenSection (P Z) closedGraph (coverGraph_isClopen A V a) row).choose_spec w
  have brow : (pt).toPresheafFiber Y₀ w (P Z).obj row = coverBasisGerm R (pt) Z ((pt).fiber.map b y) := by
    rw [coverBasisSection_germ,Functor.map_comp,types_comp_apply,first]
  have pred := coverGraph_geometricPoint p a w
  rw [first,second] at pred
  rw [ef,fibreHomMap_germ,← nv]
  refine atW.trans ((congrArg ((pt).toPresheafFiber Y₀ w (P Z).obj) hat).trans (eg.trans ?_))
  by_cases h : v = (pt).fiber.map a y
  · simp only [ite_eq_left h,ite_eq_left (pred.mpr h),brow]
  · simp only [ite_eq_right h,ite_eq_right (fun t ↦ h (pred.mp t))]

end DimensionGrowth.EtaleCompactSections
