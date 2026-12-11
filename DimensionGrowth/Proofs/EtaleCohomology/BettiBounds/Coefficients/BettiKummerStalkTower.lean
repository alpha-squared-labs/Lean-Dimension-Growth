/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteOpenSupport
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerWeightedFrobenius
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignAdicSummand

/-! The entire signed coefficient tower at a geometric point retained by an
additive constructible cut is free of rank one over the integral group ring
after taking its limit. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
namespace DimensionGrowth
open EndpointOrthogonality KummerSign ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A Ω : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Field Ω] [IsAlgClosed Ω] (r u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (f : A →+* Ω)
local notation "Λ" => Integral k
local notation "M" => ModuleCat.{0} (Λ)
local notation "X" => Spec (.of A)
local notation "J" => (X).smallEtaleTopology
local notation "D" => fourierIntegralLevelDiagram (k := k) r
local notation "L" => signSheaf u et (Λ)
local notation "s" => Spec.map (CommRingCat.ofHom f)
local notation "Φ" => Scheme.pointSmallEtale (s)

/-- Individual identifications after cutting suffice, as the signed
successor maps retain the scalar double lift of the original tower. -/
@[no_expose] def bettiKummerRegularStalk (hu : IsUnit u) (two : IsUnit (2 : A))
    (cut : AffineModules A (Λ) ⥤ AffineModules A (Λ)) [cut.Additive]
    (inside : ∀ F, Nonempty ((Φ).sheafFiber.obj (cut.obj F) ≅ (Φ).sheafFiber.obj F)) :
    regularCoefficientDiagram k ≅ ((tensorDiagram (D)).obj (L) ⋙ cut) ⋙ (Φ).sheafFiber := by
  let T := tensorRight (L).obj
  have : T.Additive := by
    constructor
    intro source target g h
    apply NatTrans.ext
    funext W
    change (g.app W + h.app W) ▷ (L).obj.obj W = g.app W ▷ (L).obj.obj W + h.app W ▷ (L).obj.obj W
    exact MonoidalPreadditive.add_whiskerRight _ _
  let S := sheafToPresheaf (J) (M) ⋙ T ⋙ presheafToSheaf (J) (M)
  let F := (Φ).sheafFiber (A := M)
  have : F.Additive := F.additive_of_preserves_binary_products
  let V := S ⋙ cut ⋙ F
  let line : F.obj (L) ≅ 𝟙_ (M) := (stalkLine u et f (Λ) hu two).toModuleIso
  let regular := bettiRegularPhaseStalk (k := k) r (s)
  let tensor (G : AffineModules A (Λ)) : S.obj G ≅ G ⊗ (L) :=
    (Functor.Monoidal.μIso (presheafToSheaf (J) (M)) G.obj (L).obj).symm ≪≫
      ((sheafificationIso G).symm ⊗ᵢ (sheafificationIso (L)).symm)
  let coord (a : ℕ) : V.obj ((D).obj (op a)) ≅ regularLevelModule k a :=
    (inside (S.obj ((D).obj (op a)))).some ≪≫ F.mapIso (tensor _) ≪≫ (Functor.Monoidal.μIso F ((D).obj (op a)) (L)).symm ≪≫
    (Iso.refl _ ⊗ᵢ line) ≪≫ ρ_ _ ≪≫ (regular.app (op a)).symm
  apply regularTowerIso
  · intro a
    exact regularReduction_epi_of_doubleLift ((D).map (homOfLE a.le_succ).op) V a
      (phaseLevel_doubleLift r a) (coord (a+1)) (coord a)
  · exact fun a ↦ ⟨(coord a).symm⟩

end DimensionGrowth
