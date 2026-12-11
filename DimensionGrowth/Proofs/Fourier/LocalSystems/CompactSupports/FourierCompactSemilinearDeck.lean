/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionDeck
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramCompact
import all DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramCompact

/-! A semilinear map on the open, extended by zero, intertwines the
geometric deck comparisons whenever its original coefficient map does. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleLinearHom
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
variable {R S : Type} [CommRing R] [CommRing S] (h : R →+* S)
local notation "M" A:arg => ModuleCat.{0} A
local notation "r" Y:arg => restrictCoeff Y h
local notation "o" A:arg => (openSite j).sheafPushforwardContinuous (M A) U.smallEtaleTopology X.smallEtaleTopology
local notation "adj" A:arg => extensionByZeroAdjunction (R := A) j
local notation "E" A:arg => extensionByZero j A

theorem extendCoefficientMap_unit {F : ModSheaf U R} {G : ModSheaf U S} (v : F ⟶ (r U).obj G) :
    (adj R).homEquiv _ _ (extendCoefficientMap j h v) = v ≫ (r U).map ((adj S).unit.app G) :=
  (Equiv.apply_symm_apply ..)

theorem extendCoefficientMap_natural {F F' : ModSheaf U R} {G G' : ModSheaf U S}
    {v : F ⟶ (r U).obj G} {v' : F' ⟶ (r U).obj G'} (s : F ⟶ F') (t : G ⟶ G')
    (sq : s ≫ v' = v ≫ (r U).map t) :
    (E R).map s ≫ extendCoefficientMap j h v' = extendCoefficientMap j h v ≫ (r X).map ((E S).map t) := by
  apply ((adj R).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right,
    extendCoefficientMap_unit,extendCoefficientMap_unit,← Category.assoc,sq]
  change (v ≫ (r U).map t) ≫ (r U).map ((adj S).unit.app G') =
    (v ≫ (r U).map ((adj S).unit.app G)) ≫ (r U).map ((o S).map ((E S).map t))
  simp only [Category.assoc,← Functor.map_comp]
  exact congrArg (v ≫ ·) ((r U).congr_map ((adj S).unit.naturality t))

/-- Restriction through compact cohomology will use this explicit
isomorphism, whose adjoint on the open is the usual coefficient map. -/
def compactRestrictionExtensionNat : (r U) ⋙ (E R) ≅ (E S) ⋙ (r X) :=
  NatIso.ofComponents (fun F ↦ fourierCompactRestrictionIso j h F) (fun f ↦
    extendCoefficientMap_natural j h (v := 𝟙 _) (v' := 𝟙 _) ((r U).map f) f (by simp))

variable (a : U ≅ U) (b : X ≅ X) (hi : a.hom ≫ j = j ≫ b.hom)
local notation "A" C:arg => isoRestriction a (M C)
local notation "B" C:arg => isoRestriction b (M C)
local notation "η" C:arg => openDeckRestriction (R := C) a b hi
local notation "e" F:arg => openDeckExtensionIso a b hi F

private theorem deckOpenRestriction_forget (G : ModSheaf X S) :
    (r U).map ((η S).hom.app G) = (η R).hom.app ((r X).obj G) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  change (ModuleCat.restrictScalars h).map (((η S).hom.app G).hom.app W) = _
  rw [openDeckRestriction_app,openDeckRestriction_app]
  rfl

private theorem deckOpenRestriction_forget_inv (G : ModSheaf X S) :
    (r U).map ((η S).inv.app G) = (η R).inv.app ((r X).obj G) := by
  have h' : (r U).mapIso ((η S).app G) = (η R).app ((r X).obj G) := Iso.ext (deckOpenRestriction_forget j h a b hi G)
  exact congrArg Iso.inv h'

/-- Changing coefficients commutes with the actual extension of the
geometric deck comparison, by its defining adjunction on the open. -/
theorem extendCoefficientMap_deck {F : ModSheaf U R} {G : ModSheaf U S}
    (v : F ⟶ (r U).obj G) :
    extendCoefficientMap j h ((A R).map v) ≫ (r X).map (e G).hom =
      (e F).hom ≫ (B R).map (extendCoefficientMap j h v) := by
  let V := extendCoefficientMap j h v
  apply ((adj R).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right,Adjunction.homEquiv_naturality_right,
    extendCoefficientMap_unit,openDeckExtensionIso_adjunct]
  have src : (adj S).unit.app ((A S).obj G) ≫ (o S).map (e G).hom =
      (A S).map ((adj S).unit.app G) ≫ (η S).inv.app ((E S).obj G) :=
    (openDeckExtensionIso_adjunct a b hi G)
  have tgt : (adj R).unit.app F ≫ (o R).map V = v ≫ (r U).map ((adj S).unit.app G) :=
    extendCoefficientMap_unit j h v
  have move := (η R).inv.naturality V
  change (A R).map ((o R).map V) ≫ (η R).inv.app ((r X).obj ((E S).obj G)) =
    (η R).inv.app ((E R).obj F) ≫ (o R).map ((B R).map V) at move
  change ((A R).map v ≫ (r U).map ((adj S).unit.app ((A S).obj G))) ≫ (r U).map ((o S).map (e G).hom) =
    ((A R).map ((adj R).unit.app F) ≫ (η R).inv.app ((E R).obj F)) ≫ (o R).map ((B R).map V)
  rw [Category.assoc,← Functor.map_comp,src,Functor.map_comp,deckOpenRestriction_forget_inv,
    Category.assoc,← move]
  have mapped := (A R).congr_map tgt
  rw [Functor.map_comp,Functor.map_comp] at mapped
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (η R).inv.app ((r X).obj ((E S).obj G))) mapped.symm).trans (Category.assoc _ _ _))

/-- The descended pullbacks also commute, allowing semilinear maps. -/
theorem extendCoefficientMap_deckAction {F : ModSheaf U R} {G : ModSheaf U S}
    (v : F ⟶ (r U).obj G) (u : (A R).obj F ⟶ F) (t : (A S).obj G ⟶ G)
    (sq : u ≫ v = (A R).map v ≫ (r U).map t) :
    ((e F).inv ≫ (E R).map u) ≫ extendCoefficientMap j h v =
      (B R).map (extendCoefficientMap j h v) ≫ (r X).map ((e G).inv ≫ (E S).map t) := by
  have co := extendCoefficientMap_deck j h a b hi v
  let e₀ := (r X).mapIso (e G)
  apply (cancel_epi (e F).hom).mp
  simp only [Category.assoc,Iso.hom_inv_id_assoc,Functor.map_comp]
  rw [← Category.assoc,← co,Category.assoc]
  change _ = _ ≫ e₀.hom ≫ e₀.inv ≫ _
  rw [Iso.hom_inv_id_assoc]
  exact extendCoefficientMap_natural j h u t sq

end DimensionGrowth.Fourier
