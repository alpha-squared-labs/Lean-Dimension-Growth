/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactModuleDeck
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricFrobeniusTwist

/-! Equivariance on the original compact cohomology groups of the
geometric fibre. On the module Ext side use the Stacks restriction along
the base-changed geometric Frobenius and arithmetic descent on coefficients. -/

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
local notation "M" => ModuleCat.{1} R
local notation "A" => AddCommGrpCat.{1}
local notation "U" => sheafCompose (J) (forget₂ (M) (A))
local notation "L" => sheafCompose (J) AddCommGrpCat.uliftFunctor.{1,0}
local notation "Z₁" => AddCommGrpCat.of (ULift.{1} ℤ)

local instance : HasSheafify (J) (A) :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance : HasExt.{1} (Sheaf (J) (A)) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} (J) (A)
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} (J) (A)
  exact hasExt_of_enoughInjectives.{1} _
local instance compactFrobeniusModuleExt (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology (M)) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology (M)
  have := etaleModules_enoughInjectives.{0,0} R S
  exact hasExt_of_enoughInjectives.{1} _

section Deck
variable (f : T ⟶ Y) (a : T ≅ T) (ha : a.hom ≫ f = f)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "P" => isoRestriction a (A)
local notation "c" => isoRestrictionConstant a (A) Z₁
local notation "e" => geometricCompactCoefficientIso j R f F
local notation "d" => (geometricCompactModuleDeck j R f a ha F).hom
local notation "F₀" => compactAbelianSheaf j F
local notation "h" => (deckArithmeticIso f a ha AddCommGrpCat.{0}).hom.app (F₀)

/-- The coefficient comparison carries arithmetic descent to module
descent on each étale neighbourhood. -/
theorem geometricCompactCoefficientIso_deck :
    (P).map (e).hom ≫ (U).map (d) = (L).map (h) ≫ (e).hom := by
  rw [geometricCompactModuleDeck_forget, geometricCompactAbelianDeck_app]
  change (P).map (e).hom ≫ (P).map (e).inv ≫ _ ≫ _ = _
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, (P).map_id, Category.id_comp]
  rfl

private theorem geometricCompactClass_deck (n : ℕ)
    (x : ((arithmeticPullback f AddCommGrpCat.{0}).obj (F₀)).H.{0} n) :
    Sheaf.H.map (e).hom n (smallEtaleClassLift _ n ((deckCohomology f a ha n).app (F₀) x)) =
    Sheaf.H.map ((U).map (d)) n (Sheaf.H.pullback (P) (c) _ n
      (Sheaf.H.map (e).hom n (smallEtaleClassLift _ n x))) := by
  refine (congrArg (Sheaf.H.map (e).hom n) (coefficientLift_deckCohomology a f ha (F₀) n x)).trans ?_
  let y := smallEtaleClassLift ((arithmeticPullback f AddCommGrpCat.{0}).obj (F₀)) n x
  let z := Sheaf.H.pullback (P) (c) _ n y
  refine (Sheaf.H.map_comp_apply ((L).map (h)) (e).hom z).symm.trans ?_
  refine (congrArg (fun u ↦ Sheaf.H.map u n z) (geometricCompactCoefficientIso_deck j R f a ha F).symm).trans ?_
  exact (Sheaf.H.map_comp_apply ((P).map (e).hom) ((U).map (d)) z).trans
    (congrArg (Sheaf.H.map ((U).map (d)) n) (Sheaf.H.pullback_naturality (P) (c) (e).hom y).symm)

end Deck

variable {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  {f : Y ⟶ Spec (.of k)} {π : T ⟶ Y} {b : T ⟶ Spec (.of Ω)}
  (sq : IsPullback π b f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
  (p l : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] (hcard : Fintype.card k = p ^ l)
  (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x : Ω, σ x = x ^ Fintype.card k)
local notation "φ" => baseChangedGeometricFrobenius sq p l hcard
local notation "δ" => baseChangedConstantIso sq σ.symm
local notation "overπ" => baseChangedConstantIso_projection sq σ.symm
local notation "β" => moduleRestrictionIso R (φ) (δ) (baseChangedGeometricFrobeniusSiteIso sq p l hcard σ hσ)

/-- In every degree and for every arithmetic sheaf on the open, the
geometric compact comparison intertwines the original deck operator
with pullback along the full geometric Frobenius on Stacks module Ext,
followed by the induced arithmetic descent on coefficients. -/
theorem geometricCompactModuleExt_frobenius
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ)
    (x : ((arithmeticPullback π AddCommGrpCat.{0}).obj (compactAbelianSheaf j F)).H.{0} n) :
    geometricCompactModuleExt j R π F n ((deckCohomology π (δ) (overπ) n).app (compactAbelianSheaf j F) x) =
    (extFunctorObj (constantModuleSheaf R (J)) n).map
      ((β).hom.app _ ≫ (geometricCompactModuleDeck j R π (δ) (overπ) F).hom)
      (etaleModuleExtRestriction R (φ) _ n (geometricCompactModuleExt j R π F n x)) := by
  apply ((fourierStacksUnderlyingExtIso T R n).app _).addCommGroupIsoToAddEquiv.injective
  let d := (geometricCompactModuleDeck j R π (δ) (overπ) F).hom
  let z := geometricCompactModuleExt j R π F n x
  refine (geometricCompactModuleExt_apply j R π F n _).trans ?_
  refine (geometricCompactClass_deck j R π (δ) (overπ) F n x).trans ?_
  refine Eq.trans ?_ (moduleExtGeometricFrobenius R sq p l hcard σ hσ d z).symm
  exact congrArg (fun y ↦ Sheaf.H.map ((U).map d) n
    (Sheaf.H.pullback (isoRestriction (δ) (A)) (isoRestrictionConstant (δ) (A) Z₁)
      ((U).obj ((geometricCompactModule j R π).obj F)) n y))
    (geometricCompactModuleExt_apply j R π F n x).symm

open Stacks.Frobenius
local notation "FrobY" => (geometricFrobenius (Over.mk f) p l hcard).left
local notation "N₀" => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R) ⋙
  etaleModuleExtensionByZero.{0,0} R j

include hσ in
/-- On any cartesian model the coefficient map after Ext restriction is
the adjoint of Stacks' base change of Frobenius descent. -/
theorem geometricCompactModuleExt_baseChangeTwist
    (g : T ⟶ T) (hg : g = (φ)) (w : g ≫ π = π ≫ (FrobY))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ)
    (x : ((arithmeticPullback π AddCommGrpCat.{0}).obj (compactAbelianSheaf j F)).H.{0} n) :
    geometricCompactModuleExt j R π F n ((deckCohomology π (δ) (overπ) n).app (compactAbelianSheaf j F) x) =
    (extFunctorObj (constantModuleSheaf R (J)) n).map
      (((etaleModuleInverseImageAdj R g).homEquiv _ _).symm
        ((etaleModuleBaseChangeTwist R π g (FrobY) w
          (geometricFrobeniusPushforwardIso (Over.mk f) p l hcard (M)).hom).app ((N₀).obj F)))
      (etaleModuleExtRestriction R g _ n (geometricCompactModuleExt j R π F n x)) := by
  subst g
  have h := geometricCompactModuleExt_frobenius j R sq p l hcard σ hσ F n x
  rw [geometricCompactModuleDeck_eq_arithmetic] at h
  erw [geometricFrobeniusTwist_eq sq p l hcard σ hσ R ((N₀).obj F)] at h
  exact h

variable (fY : Y ⟶ Spec (.of k))
local notation "Yk" => Over.mk fY
local notation "πk" => fieldBaseChangeProj (Yk) Ω
local notation "sk" => IsPullback.of_hasPullback fY (specAlgebraMap k Ω)
local notation "Gk" => geometricFrobeniusBaseChange (Yk) Ω p l hcard

include hσ in
/-- On the standard geometric fibre, the comparison intertwines the
operator on the original compact group with the restriction of module
Ext followed by the adjoint of the named Stacks Frobenius twist. -/
theorem geometricCompactModuleExt_stacksFrobenius
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ)
    (x : ((arithmeticPullback (πk) AddCommGrpCat.{0}).obj (compactAbelianSheaf j F)).H.{0} n) :
    geometricCompactModuleExt j R (πk) F n ((deckCohomology (πk) (baseChangedConstantIso (sk) σ.symm)
      (baseChangedConstantIso_projection (sk) σ.symm) n).app (compactAbelianSheaf j F) x) =
      (extFunctorObj (constantModuleSheaf R (fieldBaseChange (Yk) Ω).smallEtaleTopology) n).map
        (((etaleModuleInverseImageAdj R (Gk)).homEquiv _ _).symm
          ((frobeniusBaseChangeTwist R (Yk) Ω p l hcard).app ((N₀).obj F)))
        (etaleModuleExtRestriction R (Gk) _ n (geometricCompactModuleExt j R (πk) F n x)) :=
  geometricCompactModuleExt_baseChangeTwist j R (sk) p l hcard σ hσ (Gk)
    (fieldBaseChangeGeometricFrobenius_eq (Ω := Ω) p l hcard (Yk))
    (geometricFrobeniusBaseChange_comp_fst (Yk) Ω p l hcard) F n x

end DimensionGrowth.EtaleSiteComparison
