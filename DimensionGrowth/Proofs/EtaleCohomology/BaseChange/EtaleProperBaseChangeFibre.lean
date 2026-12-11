/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicSpecialization
import TauCeti.CategoryTheory.Sites.Point.InitialElement

/-! The comparisons in SGA 4 XII, 5.2 and 5.5 for a geometric fibre
and a strictly local base. Naturality supplies one map of finite
coefficient towers and hence a map on the rational stalk of Katz's pencil. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleBaseChange
set_option quotPrecheck false
variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (f : X ⟶ Y)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "M" => ModuleCat.{0} R
local notation:max "pb" e:arg => arithmeticPullback e (ModuleCat.{0} R)
local notation:max "pf" e:arg => push e R

section GeometricFibre
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Opposite
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
local notation "S" => Spec (.of Ω)
local notation "Φ" => Scheme.pointSmallEtale (𝟙 S)
local notation:max "sectionsOf" V:arg => (sheafSections (Scheme.smallEtaleTopology V) M).obj (op (baseObject V))

/-- Over a separably closed field the identity neighbourhood computes the
stalk, by corepresentability of the geometric fibre functor. -/
def geometricPointSections : (Φ).sheafFiber (A := M) ≅ sectionsOf S := by
  let corep : (Φ).fiber.CorepresentableBy (baseObject S) :=
    { homEquiv := (Scheme.Etale.forgetFullyFaithful S).homEquiv
      homEquiv_comp := fun _ _ ↦ (Scheme.Etale.forget S).map_comp _ _ }
  exact Functor.isoWhiskerLeft _ ((Φ).presheafFiberIsoOfIsInitial M _
    (Functor.Elements.isInitialOfCorepresentableBy corep)).symm

variable {V W : Scheme.{0}} (t : V ⟶ W) (P : GrothendieckTopology.Point.{0} W.smallEtaleTopology)
  (sections : P.sheafFiber (A := ModuleCat.{0} R) ≅
    (sheafSections W.smallEtaleTopology (ModuleCat.{0} R)).obj (op (baseObject W)))

/-- If the stalk computes global sections on the base, the stalk of a
direct image computes sections on the total space. -/
def pointPushSections : (pf t) ⋙ P.sheafFiber ≅ sectionsOf V := by
  let e : (etaleBaseChange t).obj (baseObject W) ≅ baseObject V :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 W) t)) (Category.comp_id _)
  exact Functor.isoWhiskerLeft (pf t) sections ≪≫
    (sheafSections V.smallEtaleTopology M).mapIso e.op.symm

/-- Evaluate a right derived functor through an exact functor, naturally
in the resolved object. The comparison uses the same injective resolution
before and after the natural identification of ordinary functors. -/
@[no_expose] def exactPostcomp {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D] [EnoughInjectives A]
    (T : A ⥤ B) [T.Additive] (E : B ⥤ D) [E.Additive] [E.PreservesHomology]
    (H : A ⥤ D) [H.Additive] (e : T ⋙ E ≅ H) (q : ℕ) :
    T.rightDerived q ⋙ E ≅ H.rightDerived q := by
  let I := fun (X : A) ↦ InjectiveResolution.of X
  let K := fun (X : A) ↦ (T.mapHomologicalComplex _).obj (I X).cocomplex
  let c := Functor.mapHomologicalComplexCompIso e (.up ℕ)
  let cmp := fun X ↦ E.mapIso ((I X).isoRightDerivedObj T q) ≪≫
    (((K X).sc q).mapHomologyIso E).symm ≪≫ (homologyFunctor D _ q).mapIso (c.app (I X).cocomplex) ≪≫
    ((I X).isoRightDerivedObj H q).symm
  refine NatIso.ofComponents cmp fun {X Y} h ↦ ?_
  let i := InjectiveResolution.desc h (I Y) (I X)
  let it := (T.mapHomologicalComplex _).map i
  let ie := (E.mapHomologicalComplex _).map it
  let ih := (H.mapHomologicalComplex _).map i
  have w := InjectiveResolution.desc_commutes_zero h (I Y) (I X)
  have h1 : CommSq (E.map ((T.rightDerived q).map h)) (E.map ((I X).isoRightDerivedObj T q).hom)
      (E.map ((I Y).isoRightDerivedObj T q).hom) (E.map (homologyMap it q)) :=
    ⟨by rw [← E.map_comp,← E.map_comp]
        exact congrArg E.map (InjectiveResolution.isoRightDerivedObj_hom_naturality h (I X) (I Y) i w T q)⟩
  have h2 : CommSq (E.map (homologyMap it q)) (((K X).sc q).mapHomologyIso E).inv
      (((K Y).sc q).mapHomologyIso E).inv (homologyMap ie q) :=
    ⟨ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ q).map it) E⟩
  have h3 : CommSq (homologyMap ie q) (homologyMap (c.hom.app (I X).cocomplex) q)
      (homologyMap (c.hom.app (I Y).cocomplex) q) (homologyMap ih q) := by
    constructor
    rw [← homologyMap_comp,← homologyMap_comp]
    exact congrArg (homologyMap · q) (c.hom.naturality i)
  have h4 : CommSq (homologyMap ih q) ((I X).isoRightDerivedObj H q).inv
      ((I Y).isoRightDerivedObj H q).inv ((H.rightDerived q).map h) :=
    ⟨(InjectiveResolution.isoRightDerivedObj_inv_naturality h (I X) (I Y) i w H q).symm⟩
  exact (h1.vert_comp (h2.vert_comp (h3.vert_comp h4))).w

/-- Exactness of the stalk and the same injective resolution identify
this stalk of R^q t_* with H^q of the total space, naturally in the coefficients. -/
@[no_expose] def higherPushSectionsNat (q : ℕ) :
    (pf t).rightDerived q ⋙ P.sheafFiber ≅ (sectionsOf V).rightDerived q := by
  have : (P.sheafFiber (A:=M)).Additive := P.sheafFiber.additive_of_preserves_binary_products
  exact exactPostcomp (pf t) P.sheafFiber (sectionsOf V) (pointPushSections t P sections) q

/-- The higher direct image to a geometric point computes the cohomology
of the geometric fibre over its separably closed field. -/
def pointHigherPush (t : V ⟶ Spec (CommRingCat.of Ω)) (G : Sheaf V.smallEtaleTopology M) (q : ℕ) :
    (Φ).sheafFiber.obj (((pf t).rightDerived q).obj G) ≅ ((sectionsOf V).rightDerived q).obj G :=
  (higherPushSectionsNat t (Φ) geometricPointSections q).app G

variable (s : Spec (CommRingCat.of Ω) ⟶ Y)

/-- The SGA 4 XII comparison from the stalk to the cohomology of the
geometric fibre, natural in the sheaf on X. -/
def stalkToFibreNat (q : ℕ) :
    (pf f).rightDerived q ⋙ (Scheme.pointSmallEtale s).sheafFiber ⟶
      (pb (pullback.fst f s)) ⋙ (sectionsOf (pullback f s)).rightDerived q := by
  let e : (pb s) ⋙ (Φ).sheafFiber ≅ (Scheme.pointSmallEtale s).sheafFiber :=
    arithmeticPullbackStalk s M (𝟙 S) ≪≫
      eqToIso (congrArg (fun x : Spec (CommRingCat.of Ω) ⟶ Y ↦
        (Scheme.pointSmallEtale x).sheafFiber (A:=M)) (Category.id_comp s))
  let t := pullback.snd f s
  let c := higherNat (R:=R) f s (pullback.fst f s) t pullback.condition q
  let h := higherPushSectionsNat t (Φ) (geometricPointSections (R:=R) (Ω:=Ω)) q
  exact (Functor.whiskerLeft ((pf f).rightDerived q) e.inv) ≫
    (Functor.associator _ _ _).inv ≫ (Functor.whiskerRight c (Φ).sheafFiber) ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ h.hom

/-- The stalk of R^q f_* at s maps to the actual cohomology of its
geometric fibre, for every q and every module sheaf. -/
def stalkToFibre (q : ℕ) :
    (Scheme.pointSmallEtale s).sheafFiber.obj (((pf f).rightDerived q).obj F) ⟶
      ((sectionsOf (pullback f s)).rightDerived q).obj ((pb (pullback.fst f s)).obj F) :=
  (stalkToFibreNat f s q).app F

section Adic
open EtaleSpecialization
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Zℓ" => ℤ_[ℓ]
local notation "coeff" => coefficientTower ℓ ⋙ constantSheaf X.smallEtaleTopology (ModuleCat.{0} Zℓ)
local notation "resFibre" => arithmeticPullback (pullback.fst f s) (ModuleCat.{0} Zℓ)

/-- Cohomology of the geometric fibre with the pulled-back finite
coefficient sheaves at all precisions, including their reduction maps. -/
def fibreTower (q : ℕ) : ℕᵒᵖ ⥤ ModuleCat.{0} Zℓ :=
  (coeff) ⋙ (resFibre) ⋙ ((sheafSections (pullback f s).smallEtaleTopology (ModuleCat.{0} Zℓ)).obj
    (op (baseObject (pullback f s)))).rightDerived q

def fibreTowerComparison (q : ℕ) :
    directImageTower ℓ f q ⋙ (Scheme.pointSmallEtale s).sheafFiber ⟶ fibreTower f s ℓ q :=
  Functor.whiskerLeft (coeff) (stalkToFibreNat (R:=Zℓ) f s q)

/-- Base change on the actual rational stalk in Katz's pencil: first
take the limit of the finite coefficient maps, then extend scalars. -/
def rationalStalkToFibre (q : ℕ) :
    rationalStalk ℓ (directImageTower ℓ f q) (Scheme.pointSmallEtale s) ⟶
    (ModuleCat.extendScalars (algebraMap Zℓ ℚ_[ℓ])).obj (limit (fibreTower f s ℓ q)) :=
  (ModuleCat.extendScalars (algebraMap Zℓ ℚ_[ℓ])).map (lim.map (fibreTowerComparison f s ℓ q))

/-- Finite-level proper base change suffices at rational precision; no
commutation of higher direct image with an inverse limit is assumed. -/
theorem rationalStalkToFibre_isIso (q : ℕ)
    (level : ∀ n, IsIso (stalkToFibre f ((coeff).obj n) s q)) :
    IsIso (rationalStalkToFibre f s ℓ q) := by
  let c := fibreTowerComparison f s ℓ q
  have : ∀ n, IsIso (c.app n) := level
  have := NatIso.isIso_of_isIso_app c
  exact inferInstanceAs (IsIso ((ModuleCat.extendScalars (algebraMap Zℓ ℚ_[ℓ])).map (lim.map c)))

end Adic

section StrictLocal
variable (A : CommRingCat.{0}) [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
local notation "closedPt" => HenselianPoint.localClosedPoint A
local notation "P₀" => Scheme.pointSmallEtale closedPt

/-- Hensel lifting makes the identity neighbourhood initial at the
closed point of a strictly local base, for module coefficients at every precision. -/
def strictLocalSections : (P₀).sheafFiber (A := M) ≅ sectionsOf (Spec A) := by
  let B := baseObject (Spec A)
  let x : (P₀).fiber.obj B := Over.homMk closedPt (Category.comp_id _)
  have init : IsInitial ((P₀).fiber.elementsMk B x) := by
    apply Functor.Elements.isInitialOfExistsUnique
    intro U y
    obtain ⟨h,⟨over,closed⟩,uniq⟩ := HenselianPoint.existsUnique_lift_localClosedPoint A U.hom y.left
      (by simpa using Over.w y)
    exact ⟨MorphismProperty.Over.homMk h over, Over.OverMorphism.ext closed, fun v hv ↦
      MorphismProperty.Over.Hom.ext (uniq v.left ⟨MorphismProperty.Over.w v, congrArg Over.Hom.left hv⟩)⟩
  exact Functor.isoWhiskerLeft _ ((P₀).presheafFiberIsoOfIsInitial M x init).symm

variable (t : V ⟶ Spec A) (G : Sheaf V.smallEtaleTopology (ModuleCat.{0} R))

/-- Over a strictly local base the source of the proper base change
comparison is ordinary cohomology of the total space, without properness. -/
def strictLocalHigherPush (q : ℕ) :
    (P₀).sheafFiber.obj (((pf t).rightDerived q).obj G) ≅ ((sectionsOf V).rightDerived q).obj G :=
  (higherPushSectionsNat t (P₀) (strictLocalSections A) q).app G

/-- For a strictly local base the comparison of SGA 4 XII, 5.2(iii)
reduces to bijectivity
of this map from total-space cohomology to special-fibre cohomology. -/
def strictLocalRestriction (q : ℕ) :
    ((sectionsOf V).rightDerived q).obj G ⟶
    ((sectionsOf (pullback t closedPt)).rightDerived q).obj ((pb (pullback.fst t closedPt)).obj G) :=
  (strictLocalHigherPush A t G q).inv ≫ stalkToFibre t G closedPt q

theorem strictLocalRestriction_isIso_iff (q : ℕ) :
    IsIso (strictLocalRestriction A t G q) ↔ IsIso (stalkToFibre t G closedPt q) := by
  let e := strictLocalHigherPush A t G q
  change IsIso (e.inv ≫ _) ↔ _
  constructor
  · intro h
    exact IsIso.of_isIso_comp_left e.inv _
  · intro h
    infer_instance

end StrictLocal
end GeometricFibre
end DimensionGrowth.EtaleBaseChange
