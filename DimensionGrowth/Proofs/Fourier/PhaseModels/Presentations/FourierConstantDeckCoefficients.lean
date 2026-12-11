/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactSemilinearDeck
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAutomorphismCohomology
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison

/-! The geometric deck pullback on the actual compact cohomology of a
constant module is natural in the module, also for semilinear maps. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleLinearHom
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (a : U ≅ U) (b : X ≅ X) (hi : a.hom ≫ j = j ≫ b.hom)
variable {R S : Type} [CommRing R] [CommRing S] (h : R →+* S)
local notation "M" A:arg => ModuleCat.{0} A
local notation "constM" A:arg => constantSheaf U.smallEtaleTopology (M A)
local notation "E" A:arg => extensionByZero j A
local notation "res" => ModuleCat.restrictScalars.{0} h
local notation "r" Y:arg => restrictCoeff Y h
local notation "A" C:arg => isoRestriction a (M C)
local notation "B" C:arg => isoRestriction b (M C)
local notation "v₀" N:arg => isoRestrictionConstant a (M R) N
local notation "v₁" N:arg => isoRestrictionConstant a (M S) N
local notation "c" N:arg => (constantCommuteCompose U.smallEtaleTopology (res)).app N

private theorem restriction_section (N : M S) (V : U.Etaleᵒᵖ) :
    (toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj ((res).obj N))).app V ≫
      (c N).inv.hom.app V =
    (res).map ((toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj N)).app V) := by
  let J := U.smallEtaleTopology
  let P := (Functor.const U.Etaleᵒᵖ).obj N
  let f := (Functor.constComp U.Etaleᵒᵖ N (res)).inv
  change _ ≫ (sheafifyMap J f).app V ≫ (sheafifyComposeIso J (res) P).hom.app V = _
  have h₀ := NatTrans.congr_app (toSheafify_naturality J f) V
  have g := NatTrans.congr_app (sheafComposeIso_hom_fac J (res) P) V
  simp only [NatTrans.comp_app] at h₀ g
  rw [← Category.assoc,← h₀,Category.assoc,g]
  exact Category.id_comp _

private theorem deck_section {C : Type*} [Category* C] [HasWeakSheafify U.smallEtaleTopology C]
    (N : C) (V : U.Etaleᵒᵖ) :
    (toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj N)).app V ≫
      (isoRestrictionConstant a C N).hom.app V =
    (toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj N)).app ((openSite a.hom).op.obj V) :=
  NatTrans.congr_app (toSheafify_sheafifyLift _ _ _) V

theorem constantDeck_restrict (N : M S) :
    (c N).inv ≫ (r U).map (v₁ N) = (v₀ ((res).obj N)) ≫ (A R).map (c N).inv := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext U.smallEtaleTopology _ _ ((r U).obj ((A S).obj ((constM S).obj N))).property
  apply NatTrans.ext
  funext V
  change _ ≫ (c N).inv.hom.app V ≫ (res).map ((v₁ N).hom.app V) =
    _ ≫ (v₀ ((res).obj N)).hom.app V ≫ (c N).inv.hom.app ((openSite a.hom).op.obj V)
  rw [← Category.assoc,restriction_section,← Functor.map_comp,deck_section]
  symm
  rw [← Category.assoc,deck_section,restriction_section]

theorem constantDeck_natural {L N : M R} (f : L ⟶ N) :
    (constM R).map f ≫ (v₀ N) = (v₀ L) ≫ (A R).map ((constM R).map f) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext U.smallEtaleTopology _ _ ((A R).obj ((constM R).obj N)).property
  apply NatTrans.ext
  funext V
  let g := (Functor.const U.Etaleᵒᵖ).map f
  have nat W := NatTrans.congr_app (toSheafify_naturality U.smallEtaleTopology g) W
  simp only [NatTrans.comp_app] at nat
  change _ ≫ (sheafifyMap U.smallEtaleTopology g).app V ≫ (v₀ N).hom.app V =
    _ ≫ (v₀ L).hom.app V ≫ (sheafifyMap U.smallEtaleTopology g).app ((openSite a.hom).op.obj V)
  rw [← Category.assoc,← nat,Category.assoc,deck_section,← Category.assoc,deck_section,← nat]
  rfl

/-- The actual module endomorphism obtained by pullback on the compactification
and the extension-by-zero comparison with the automorphism of the open. -/
def compactDeckAction {F : ModSheaf U R} (u : (A R).obj F ⟶ F) (d : ℕ) :
    Module.End R ((fourierCompactModuleFunctor j R d).obj F) :=
  let w := (openDeckExtensionIso a b hi F).inv ≫ (E R).map u
  ((fourierModuleCohomologyFunctor X R d).map w).hom.comp
    (isoModuleCohomologyPullback b ((E R).obj F) d)

theorem compactDeckAction_semilinear {F : ModSheaf U R} {G : ModSheaf U S}
    (v : F ⟶ (r U).obj G) (u : (A R).obj F ⟶ F) (t : (A S).obj G ⟶ G)
    (sq : u ≫ v = (A R).map v ≫ (r U).map t) (d : ℕ)
    (x : (fourierCompactModuleFunctor j R d).obj F) :
    moduleCohomologyMap h (extendCoefficientMap j h v) d (compactDeckAction j a b hi u d x) =
      compactDeckAction j a b hi t d (moduleCohomologyMap h (extendCoefficientMap j h v) d x) := by
  let W := extendCoefficientMap j h v
  let w := (openDeckExtensionIso a b hi F).inv ≫ (E R).map u
  let w' := (openDeckExtensionIso a b hi G).inv ≫ (E S).map t
  let Φ := fourierModuleCohomologyFunctor X R d
  let y := isoModuleCohomologyPullback b ((E R).obj F) d x
  have hom : w ≫ W = (B R).map W ≫ (r X).map w' := extendCoefficientMap_deckAction j h a b hi v u t sq
  have eq := (Φ.map_comp w W).symm.trans ((Φ.congr_map hom).trans (Φ.map_comp ((B R).map W) ((r X).map w')))
  change Φ.map W (Φ.map w y) =
    (fourierModuleCohomologyFunctor X S d).map w' (isoModuleCohomologyPullback b ((E S).obj G) d (moduleCohomologyMap h W d x))
  rw [isoModuleCohomologyPullback_naturality b h W d x]
  exact ConcreteCategory.congr_hom eq y
end DimensionGrowth.Fourier
