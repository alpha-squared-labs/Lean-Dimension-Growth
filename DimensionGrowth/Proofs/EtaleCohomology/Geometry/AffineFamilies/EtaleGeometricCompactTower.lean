/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricCompactFrobenius
public import Mathlib.Algebra.Category.Grp.Ulift

/-! Inverse systems of arithmetic sheaves over a fixed coefficient ring,
including integral lattices and towers of their finite quotients. The
geometric compact comparison uses the actual maps of the diagram. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y T : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (R : Type) [CommRing R]
local notation "J" => T.smallEtaleTopology
local notation "A" => AddCommGrpCat.{1}
local notation "M" => ModuleCat.{1} R
local notation "L" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "C" => extensionByZero j R ⋙ sheafCompose Y.smallEtaleTopology
  (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
local instance : HasSheafify (J) (A) :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance : HasExt.{0} (Sheaf (J) AddCommGrpCat.{0}) := by
  infer_instance
local instance : HasExt.{1} (Sheaf (J) (A)) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} (J) (A)
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} (J) (A)
  exact hasExt_of_enoughInjectives.{1} _
local instance compactTowerModuleExt (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology (M)) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology (M)
  have := etaleModules_enoughInjectives.{0,0} R S
  exact hasExt_of_enoughInjectives.{1} _

variable (π : T ⟶ Y) (n : ℕ)
local notation "H" => (C) ⋙ arithmeticPullback π AddCommGrpCat.{0} ⋙ Sheaf.functorH.{0,0} (J) n
local notation "E" => geometricCompactModule j R π ⋙ extFunctorObj (constantModuleSheaf R (J)) n

/-- The geometric compact comparison is a natural isomorphism on the
category of sheaves over the original arithmetic open. -/
def geometricCompactModuleExtIso : (H) ⋙ (L) ≅ (E) := by
  have := (smallEtaleCoefficientLiftProperties T).1
  have := (smallEtaleCoefficientLiftProperties T).2
  exact Functor.isoWhiskerLeft ((C) ⋙ arithmeticPullback π AddCommGrpCat.{0})
      (coefficientLiftCohomologyIso.{0,1} (J) n) ≪≫
    Functor.isoWhiskerRight (geometricCompactCoefficientComparison j R π) (Sheaf.functorH.{1,1} (J) n) ≪≫
    Functor.isoWhiskerLeft _ (fourierStacksUnderlyingExtIso T R n).symm

theorem geometricCompactModuleExtIso_apply (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (x : ((H).obj F : AddCommGrpCat.{0})) :
    (geometricCompactModuleExtIso j R π n).hom.app F (ULift.up x) = geometricCompactModuleExt j R π F n x := by
  apply ((fourierStacksUnderlyingExtIso T R n).app _).addCommGroupIsoToAddEquiv.injective
  refine Eq.trans ?_ (geometricCompactModuleExt_apply j R π F n x).symm
  exact ConcreteCategory.congr_hom ((fourierStacksUnderlyingExtIso T R n).inv_hom_id_app
    ((geometricCompactModule j R π).obj F)) (Sheaf.H.map (geometricCompactCoefficientIso j R π F).hom n
      (smallEtaleClassLift _ n x))

variable {I : Type} [Category.{0} I] (D : I ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} R))

/-- The inverse limit of the project's geometric compact groups agrees
with the inverse limit of the Stacks module Ext groups, with transition
maps induced by the given coefficient morphisms. -/
def geometricCompactModuleExtLimit :
    (L).obj (limit (D ⋙ (H))) ≅ limit (D ⋙ (E)) :=
  preservesLimitIso (L) (D ⋙ (H)) ≪≫ lim.mapIso (Functor.isoWhiskerLeft D (geometricCompactModuleExtIso j R π n))

theorem geometricCompactModuleExtLimit_π (i : I) (x : ↑(limit (D ⋙ (H)) : AddCommGrpCat.{0})) :
    limit.π (D ⋙ (E)) i ((geometricCompactModuleExtLimit j R π n D).hom (ULift.up x)) =
    geometricCompactModuleExt j R π (D.obj i) n (limit.π (D ⋙ (H)) i x) := by
  let e := Functor.isoWhiskerLeft D (geometricCompactModuleExtIso j R π n)
  let y := (preservesLimitIso (L) (D ⋙ (H))).hom (ULift.up x)
  refine (ConcreteCategory.congr_hom (limMap_π e.hom i) y).trans ?_
  refine Eq.trans (congrArg (e.hom.app i)
    (ConcreteCategory.congr_hom (preservesLimitIso_hom_π (L) (D ⋙ (H)) i) (ULift.up x))) ?_
  exact geometricCompactModuleExtIso_apply j R π n (D.obj i) _

variable {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  {f : Y ⟶ Spec (.of k)} {b : T ⟶ Spec (.of Ω)}
  (sq : IsPullback π b f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
  (p l : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] (hcard : Fintype.card k = p ^ l)
  (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x : Ω, σ x = x ^ Fintype.card k)
local notation "φ" => baseChangedGeometricFrobenius sq p l hcard
local notation "δ" => baseChangedConstantIso sq σ.symm
local notation "overπ" => baseChangedConstantIso_projection sq σ.symm
local notation "β" => moduleRestrictionIso R (φ) (δ) (baseChangedGeometricFrobeniusSiteIso sq p l hcard σ hσ)
local notation "deck" => Functor.whiskerLeft (D ⋙ (C)) (deckCohomology π (δ) (overπ) n)

/-- Every projection of the integral inverse-limit Frobenius is the Stacks
Ext restriction by the full geometric Frobenius followed by arithmetic
descent at that level. This uses no exactness of inverse limits. -/
theorem geometricCompactModuleExtLimit_frobenius_π (i : I) (x : ↑(limit (D ⋙ (H)) : AddCommGrpCat.{0})) :
    limit.π (D ⋙ (E)) i ((geometricCompactModuleExtLimit j R π n D).hom (ULift.up (lim.map (deck) x))) =
    (extFunctorObj (constantModuleSheaf R (J)) n).map
      ((β).hom.app _ ≫ (geometricCompactModuleDeck j R π (δ) (overπ) (D.obj i)).hom)
      (etaleModuleExtRestriction R (φ) _ n
        (limit.π (D ⋙ (E)) i ((geometricCompactModuleExtLimit j R π n D).hom (ULift.up x)))) := by
  refine (geometricCompactModuleExtLimit_π j R π n D i _).trans ?_
  refine (congrArg (geometricCompactModuleExt j R π (D.obj i) n)
    (ConcreteCategory.congr_hom (limMap_π (deck) i) x)).trans ?_
  refine (geometricCompactModuleExt_frobenius j R sq p l hcard σ hσ (D.obj i) n _).trans ?_
  exact congrArg (fun z ↦ (extFunctorObj (constantModuleSheaf R (J)) n).map
      ((β).hom.app _ ≫ (geometricCompactModuleDeck j R π (δ) (overπ) (D.obj i)).hom)
      (etaleModuleExtRestriction R (φ) _ n z)) (geometricCompactModuleExtLimit_π j R π n D i x).symm

open Stacks.Frobenius
variable (fY : Y ⟶ Spec (.of k))
local notation "Yk" => Over.mk fY
local notation "πk" => fieldBaseChangeProj (Yk) Ω
local notation "sk" => IsPullback.of_hasPullback fY (specAlgebraMap k Ω)
local notation "Jk" => (fieldBaseChange (Yk) Ω).smallEtaleTopology
local notation "Gk" => geometricFrobeniusBaseChange (Yk) Ω p l hcard
local notation "Hk" => (C) ⋙ arithmeticPullback (πk) AddCommGrpCat.{0} ⋙ Sheaf.functorH.{0,0} (Jk) n
local notation "Ek" => geometricCompactModule j R (πk) ⋙ extFunctorObj (constantModuleSheaf R (Jk)) n
local notation "dk" => Functor.whiskerLeft (D ⋙ (C)) (deckCohomology (πk) (baseChangedConstantIso (sk) σ.symm)
  (baseChangedConstantIso_projection (sk) σ.symm) n)
local notation "N₀" => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R) ⋙
  etaleModuleExtensionByZero.{0,0} R j

include hσ in
/-- All projections of the geometric compact inverse limit carry the
original Frobenius to the Stacks restriction and its canonical coefficient
twist, on the same diagram of arithmetic modules. -/
theorem geometricCompactModuleExtLimit_stacksFrobenius_π (i : I)
    (x : ↑(limit (D ⋙ (Hk)) : AddCommGrpCat.{0})) :
    limit.π (D ⋙ (Ek)) i ((geometricCompactModuleExtLimit j R (πk) n D).hom (ULift.up (lim.map (dk) x))) =
      (extFunctorObj (constantModuleSheaf R (Jk)) n).map
        (((etaleModuleInverseImageAdj R (Gk)).homEquiv _ _).symm
          ((frobeniusBaseChangeTwist R (Yk) Ω p l hcard).app ((N₀).obj (D.obj i))))
        (etaleModuleExtRestriction R (Gk) _ n
          (limit.π (D ⋙ (Ek)) i ((geometricCompactModuleExtLimit j R (πk) n D).hom (ULift.up x)))) := by
  refine (geometricCompactModuleExtLimit_π j R (πk) n D i _).trans ?_
  refine (congrArg (geometricCompactModuleExt j R (πk) (D.obj i) n)
    (ConcreteCategory.congr_hom (limMap_π (dk) i) x)).trans ?_
  refine (geometricCompactModuleExt_stacksFrobenius j R p l hcard σ hσ fY (D.obj i) n _).trans ?_
  exact congrArg (fun z ↦ (extFunctorObj (constantModuleSheaf R (Jk)) n).map
    (((etaleModuleInverseImageAdj R (Gk)).homEquiv _ _).symm
      ((frobeniusBaseChangeTwist R (Yk) Ω p l hcard).app ((N₀).obj (D.obj i))))
    (etaleModuleExtRestriction R (Gk) _ n z)) (geometricCompactModuleExtLimit_π j R (πk) n D i x).symm

end DimensionGrowth.EtaleSiteComparison
