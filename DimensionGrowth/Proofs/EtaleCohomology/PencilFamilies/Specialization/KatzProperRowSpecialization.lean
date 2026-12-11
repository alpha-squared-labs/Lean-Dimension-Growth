/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperPencilRows
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilOrderStalkRange
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicDirectImageComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RightDerivedConstantUnitBaseChange
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois

/-! Specialization on the cohomology sheaves of the derived direct image
of the tensor unit, with the action of the original finite character ring. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleSpecialization EtaleBaseChange BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  EndpointOrthogonality.largeSheafify EndpointOrthogonality.largeInjectives EndpointOrthogonality.liftSheafification Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (A : Type) [CommRing A]
local notation "dyadic" => ModuleCat.{0} ℤ_[2]
local notation "liftAb" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "liftCoeff" => (forget₂ dyadic AddCommGrpCat.{0}) ⋙ (liftAb)
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0

abbrev properCoefficientRow (q : ℕ) : EtaleModules.{0,0} A Y :=
  (DerivedCategory.Plus.homologyFunctor _ (q : ℤ)).obj
    ((etaleModuleDerivedDirectImage.{0,0} A f).obj ((sg).obj (𝟙_ _)))

variable [Algebra ℤ_[2] A]
local notation "F₀" => (constantSheaf X.smallEtaleTopology (dyadic)).obj (ModuleCat.of ℤ_[2] A)
local notation "smallRow" q:arg => ((push f ℤ_[2]).rightDerived q).obj (F₀)

/-- The comparison is on the whole sheaf, before specializing at a point. -/
def properCoefficientRowForgetIso (q : ℕ) :
    (sheafCompose Y.smallEtaleTopology (liftAb)).obj (underlyingAbelian (smallRow q)) ≅
      (etaleModuleForgetAb.{0,0} A Y).obj (properCoefficientRow f A q) := by
  let L Z := sheafCompose (Scheme.smallEtaleTopology Z) (liftAb)
  let constantIso := (L X).mapIso (constantUnderlyingAbelian (X := X) (ModuleCat.of ℤ_[2] A)) ≪≫
    (constantCommuteCompose X.smallEtaleTopology (liftAb)).app _
  let e := (L Y).mapIso (EndpointOrthogonality.moduleHigherUnderlyingIso f (F₀) q) ≪≫
    (EndpointOrthogonality.smallEtaleHigherCoefficientLift f q).app (underlyingAbelian (F₀)) ≪≫
    ((etaleAbelianDirectImage.{0,0} f).rightDerived q).mapIso constantIso
  exact e ≪≫ (rightDerivedConstantUnitForgetIso f q A).symm ≪≫ (etaleModuleForgetAb A Y).mapIso
    ((Stacks.DerivedIndexing.rightDerivedIso (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} A f) q).app (𝟙_ _))

section Point
variable {C D : Type*} [Category* C] [Category* D] [HasColimitsOfSize.{0,0} C] [HasColimitsOfSize.{0,0} D]
    (E : C ⥤ D) [PreservesFilteredColimitsOfSize.{0,0} E] [Y.smallEtaleTopology.HasSheafCompose E]
    {Φ Ψ : Y.smallEtaleTopology.Point} (a : Ψ ⟶ Φ) (F : Sheaf Y.smallEtaleTopology C)

def pointCoeffArrow :
    Arrow.mk (a.sheafFiber.app ((sheafCompose Y.smallEtaleTopology E).obj F)) ≅
      Arrow.mk (E.map (a.sheafFiber.app F)) := by
  refine Arrow.isoMk ((Φ.presheafFiberCompIso E).app F.obj) ((Ψ.presheafFiberCompIso E).app F.obj) ?_
  symm
  change a.presheafFiber.app (F.obj ⋙ E) ≫ (Ψ.presheafFiberCompIso E).hom.app F.obj =
    (Φ.presheafFiberCompIso E).hom.app F.obj ≫ E.map (a.presheafFiber.app F.obj)
  apply Φ.presheafFiber_hom_ext
  intro U x
  rw [← Category.assoc,AffineEtaleStalk.pointMap_germ,Ψ.toPresheafFiber_presheafFiberCompIso_hom_app,
    ← Category.assoc,Φ.toPresheafFiber_presheafFiberCompIso_hom_app,← E.map_comp,AffineEtaleStalk.pointMap_germ]
end Point

variable {Φ Ψ : Y.smallEtaleTopology.Point} (a : Ψ ⟶ Φ)
local notation "forgetA" => forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1}

/-- The additive comparison intertwines the two specialization arrows. -/
def properCoefficientRowStalkArrow (q : ℕ) :
    Arrow.mk ((liftCoeff).map (a.sheafFiber.app (smallRow q))) ≅
      Arrow.mk ((forgetA).map (a.sheafFiber.app (properCoefficientRow f A q))) := by
  let e := properCoefficientRowForgetIso f A q
  let u := pointCoeffArrow (forget₂ dyadic AddCommGrpCat.{0}) a (smallRow q)
  let mid : Arrow.mk (a.sheafFiber.app ((sheafCompose Y.smallEtaleTopology (liftAb)).obj (underlyingAbelian (smallRow q)))) ≅
      Arrow.mk (a.sheafFiber.app ((etaleModuleForgetAb.{0,0} A Y).obj (properCoefficientRow f A q))) :=
    Arrow.isoMk (Φ.sheafFiber.mapIso e) (Ψ.sheafFiber.mapIso e) (a.sheafFiber.naturality e.hom)
  exact ((liftAb).mapArrow.mapIso u).symm ≪≫ (pointCoeffArrow (liftAb) a (underlyingAbelian (smallRow q))).symm ≪≫
    mid ≪≫
    pointCoeffArrow (forgetA) a _

theorem properCoefficientRow_specialization (q : ℕ) :
    (Epi (a.sheafFiber.app (smallRow q)) → Epi (a.sheafFiber.app (properCoefficientRow f A q))) ∧
    (IsIso (a.sheafFiber.app (smallRow q)) → IsIso (a.sheafFiber.app (properCoefficientRow f A q))) := by
  let e := properCoefficientRowStalkArrow f A a q
  constructor
  · intro h
    have h' : Epi ((liftCoeff).map (a.sheafFiber.app (smallRow q))) := by
      apply ConcreteCategory.epi_of_surjective
      intro y
      obtain ⟨t,ht⟩ := (ModuleCat.epi_iff_surjective _).mp h y.down
      exact ⟨ULift.up t,congrArg ULift.up ht⟩
    have h'' := ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff e).mp h'
    exact (forgetA).epi_of_epi_map h''
  · intro h
    have h' := (liftCoeff).map_isIso (a.sheafFiber.app (smallRow q))
    have := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).mp h'
    exact isIso_of_reflects_iso _ (forgetA)

variable {k K : Type} [Field k] [Fintype k] [Field K] {n r : ℕ}
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (P : ProjectivePencil K n r) (z : Alg K)
    {p : ℕ} [Fact p.Prime] [CharP K p] (odd : p ≠ 2)
local notation "Rₘ" m:arg => characterOrderLevel ι ψ (m+1)
local notation "row" m:arg q:arg => properCoefficientRow P.projection (Rₘ m) q
local notation "sp" => specializationAt (k := K) z
include odd in
/-- Katz's specialization range on the cohomology sheaves in the compact
Leray calculation, as modules over the original finite character ring. -/
theorem properOrderRow_range (m a b : ℕ) (hb : b ≤ a) (geom : P.memberGeometry z a b) :
    Epi ((sp).sheafFiber.app (row m (a+b+1))) ∧
    ∀ q : ℕ, a+b+1 < q → IsIso ((sp).sheafFiber.app (row m q)) := by
  have old := orderConstantHigherImage_range ι ψ P z odd m a b hb geom
  let cmp := fun q ↦ properCoefficientRow_specialization P.projection (Rₘ m) (sp) q
  exact ⟨(cmp _).1 old.1,fun q h ↦ (cmp q).2 (old.2 q h)⟩

open EtaleCompactSections.HenselianPoint
attribute [local instance] traitHenselian traitResidueClosed

private theorem fixes_of_specialization {S : Scheme.{0}} {T : Type} [CommRing T]
    {Φ Ψ : S.smallEtaleTopology.Point.{0}} (u : Ψ ⟶ Φ) (v : Ψ ⟶ Ψ) (eq : v ≫ u = u)
    (G : EtaleModules.{0,0} T S) (onto : Epi ((u.sheafFiber (A := ModuleCat.{1} T)).app G)) :
    (v.sheafFiber (A := ModuleCat.{1} T)).app G = 𝟙 _ := by
  apply (cancel_epi ((u.sheafFiber (A := ModuleCat.{1} T)).app G)).mp
  rw [Category.comp_id]
  simpa only [GrothendieckTopology.Point.Hom.sheafFiber_comp,NatTrans.comp_app] using
    congrArg (fun a : Ψ ⟶ Φ ↦ (a.sheafFiber (A := ModuleCat.{1} T)).app G) eq

set_option maxHeartbeats 800000 in
include odd in
theorem properOrderRow_inertia (m a b : ℕ) (hb : b ≤ a) (geom : P.memberGeometry z a b)
    (q : ℕ) (hq : a+b+1 ≤ q)
    (γ : Gal(AlgebraicClosure (FractionRing (PowerSeries (Alg K))) / FractionRing (PowerSeries (Alg K)))) :
    ((galoisEnd (trait (k := K) z) (genericLift (Ω := Alg K)) γ).sheafFiber (A := ModuleCat.{1} (Rₘ m))).app (row m q) = 𝟙 _ := by
  have rng := properOrderRow_range ι ψ P z odd m a b hb geom
  let t := trait (k := K) z
  have rel : galoisEnd t (genericLift (Ω := Alg K)) γ ≫ (sp) = (sp) :=
    genericEnd_comp_point t (geometricLift (Ω := Alg K)) _ (galois_over (genericLift (Ω := Alg K)) γ)
  refine fixes_of_specialization (T := Rₘ m) (sp) (galoisEnd t (genericLift (Ω := Alg K)) γ) rel (row m q) ?_
  rcases hq.eq_or_lt with eq | lt
  · subst q
    exact rng.1
  · exact @IsIso.epi_of_iso _ _ _ _ _ (rng.2 q lt)

end DimensionGrowth.Katz.ProjectivePencil
