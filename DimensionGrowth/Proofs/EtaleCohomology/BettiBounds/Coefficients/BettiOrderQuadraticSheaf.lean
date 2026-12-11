/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderSheafComparison
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientTensorChange

/-! The dyadic sign coefficient changes to the sign sheaf over the
character order. Its geometric definition as the image of one minus
the deck involution is preserved, including over dyadic coefficients. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EtaleLinearHom EtaleCompactSections ArtinSchreierTwist KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S] (p : R →+* S)
local notation "X" => Spec (.of A)
local notation "E" => ModuleCat.extendScalars.{0,0,0} p
local notation "W" => (Functor.whiskeringRight (X).Etaleᵒᵖ _ _).obj (E)

def extendFreeSectionsIso : freeSections R (X) ⋙ (W) ≅ freeSections S (X) := by
  let e : ModuleCat.free R ⋙ (E) ≅ ModuleCat.free S :=
    ((ModuleCat.adj R).comp (ModuleCat.extendRestrictScalarsAdj p)).leftAdjointUniq (ModuleCat.adj S)
  exact Functor.isoWhiskerLeft shrinkYoneda ((Functor.whiskeringRight _ _ _).mapIso e)

local notation "M" => (ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of S S)
@[no_expose] def splitQuadraticSheafIso (s : (M) →ₗ[R] R) (sec : ∀ a, p (s a) = a)
    (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) :
    (extendCoeff (X) p).obj (signSheaf u et R) ≅ signSheaf u et S := by
  have : PreservesFiniteLimits (E) :=
    ⟨fun _ _ _ ↦ ⟨fun {D} ↦ splitCoefficient_preservesLimit p s sec D⟩⟩
  let e := (extendFreeSectionsIso (A := A) p).app (KummerSign.siteObject u et)
  have deck_sq := (extendFreeSectionsIso (A := A) p).hom.naturality (deck u et)
  have norm : e.hom ≫ signNorm u et S = (W).map (signNorm u et R) ≫ e.hom := by
    change e.hom ≫ (𝟙 _ - _) = (W).map (𝟙 _ - _) ≫ e.hom
    rw [Functor.map_sub,(W).map_id,Preadditive.comp_sub,Preadditive.sub_comp,Category.comp_id,Category.id_comp]
    exact congrArg (_ - ·) deck_sq.symm
  let a := (PreservesImage.iso (W) (signNorm u et R)).symm ≪≫
    (im (C := (X).Etaleᵒᵖ ⥤ ModuleCat.{0} S)).mapIso (Arrow.isoMk' _ _ e e norm)
  exact extendSheafification p _ ≪≫ (presheafToSheaf (X).smallEtaleTopology (ModuleCat.{0} S)).mapIso a

end DimensionGrowth.BettiPhaseGraph
