/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleTensorPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization
public import TauCeti.AlgebraicGeometry.Compactification.Product

/-! The coefficient-sheaf comparison on the product of chosen compactifications,
for the Künneth argument in Weil II, 3.2.13. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.EtaleCompactSections
open EtaleLinearHom
attribute [local instance] Sheaf.monoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {T X Y W : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
local notation "pb" f:arg => arithmeticPullback f M
local notation "ext₀" f:arg => extensionByZero f R

/-- For a module sheaf with zero stalks outside an open, the localization
counit identifies that sheaf with the extension by zero of its restriction. -/
theorem localization_counit_isIso_of_zero_outside (j : W ⟶ T) [IsOpenImmersion j]
    (F : ModSheaf T R) (outside : ∀ x : T, x ∉ Set.range j →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) :
    IsIso ((extensionByZeroAdjunction (R := R) j).counit.app F) := by
  apply (geometricStalks_conservative.isIso_iff _).mpr
  intro x
  by_cases hx : x ∈ Set.range j
  · exact localization_interior_isIso j F (geometricPoint x) (by simpa only [geometricPoint_image] using hx)
  · apply IsZero.isIso _ (outside x hx)
    exact extensionByZero_geometricBoundary j _ (geometricPoint x) (by simpa only [geometricPoint_image] using hx)

section Immersions
variable {U V P : Scheme.{0}}

private def openPullbackCoefficient (f : T ⟶ X) (j : U ⟶ X) [IsOpenImmersion j]
    (l : P ⟶ T) [IsOpenImmersion l] (a : P ⟶ U) (w : l ≫ f = a ≫ j) :
    ((ext₀ j) ⋙ (pb f)) ⋙ (pb l) ≅ (pb a) := by
  let ψ := pb a
  let adj := extensionByZeroAdjunction (R := R) j
  have : ∀ F, IsIso (adj.unit.app F) := localizationUnitIso j
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  let e := Functor.isoWhiskerLeft (ext₀ j) (arithmeticPullbackOpenRestriction M j) ≪≫ (asIso adj.unit).symm
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (ext₀ j)
    (arithmeticPullbackSquare M f j l a w) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e ψ ≪≫ Functor.leftUnitor ψ

private theorem pullbackExtension_zero (f : T ⟶ X) (j : U ⟶ X) [IsOpenImmersion j] (F : ModSheaf U R)
    (x : T) (hx : f x ∉ Set.range j) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((pb f).obj ((ext₀ j).obj F))) := by
  apply (extensionByZero_geometricBoundary j F (geometricPoint x ≫ f) ?_).of_iso
    ((arithmeticPullbackStalk f M (geometricPoint x)).app _)
  simpa only [Scheme.Hom.comp_apply, geometricPoint_image] using hx

variable (j : U ⟶ X) [IsOpenImmersion j] (k : V ⟶ Y) [IsOpenImmersion k]
    (l : P ⟶ T) [IsOpenImmersion l] (f : T ⟶ X) (g : T ⟶ Y) (a : P ⟶ U) (b : P ⟶ V)
    (wa : l ≫ f = a ≫ j) (wb : l ≫ g = b ≫ k)
    (rangeEq : Set.range l = f ⁻¹' Set.range j ∩ g ⁻¹' Set.range k)

local notation "leftAmbient" => (ext₀ j) ⋙ (pb f)
local notation "rightAmbient" => (ext₀ k) ⋙ (pb g)
local notation "ambient" => (leftAmbient).prod (rightAmbient) ⋙ tensor _
local notation "inside" => (pb a).prod (pb b) ⋙ tensor _
local notation "K" F:arg G:arg => (pb f).obj ((ext₀ j).obj F) ⊗ (pb g).obj ((ext₀ k).obj G)

include rangeEq in
private theorem externalTensorCounit_isIso (F : ModSheaf U R) (G : ModSheaf V R) :
    IsIso ((extensionByZeroAdjunction (R := R) l).counit.app (K F G)) := by
  let A := (pb f).obj ((ext₀ j).obj F)
  let B := (pb g).obj ((ext₀ k).obj G)
  apply localization_counit_isIso_of_zero_outside
  intro x hx
  let Φ := (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber (A := M)
  apply IsZero.of_iso _ (Functor.Monoidal.μIso Φ A B).symm
  by_cases hf : f x ∈ Set.range j
  · have hg : g x ∉ Set.range k := fun hg ↦ hx (by rw [rangeEq]; exact ⟨hf,hg⟩)
    exact (tensorLeft (Φ.obj A)).map_isZero (pullbackExtension_zero g k G x hg)
  · exact (tensorRight (Φ.obj B)).map_isZero (pullbackExtension_zero f j F x hf)

include wa wb rangeEq in
/-- If the image of the source open is the intersection of the inverse images
of two target opens, extension by zero commutes with their exterior tensor
product, naturally in both coefficient sheaves. -/
def extensionByZeroExternalTensorOfSquares : (inside) ⋙ (ext₀ l) ≅ (ambient) := by
  let φ := pb l
  let e₁ := openPullbackCoefficient (R := R) f j l a wa
  let e₂ := openPullbackCoefficient (R := R) g k l b wb
  let δ : (ambient) ⋙ φ ⟶ ((leftAmbient) ⋙ φ).prod ((rightAmbient) ⋙ φ) ⋙ tensor _ := {
    app A := Functor.OplaxMonoidal.δ φ _ _
    naturality _ _ w := (Functor.OplaxMonoidal.δ_natural φ ((leftAmbient).map w.1) ((rightAmbient).map w.2)).symm }
  have : ∀ A, IsIso (δ.app A) := fun A ↦ pullbackTensor_isIso l _ _
  have : IsIso δ := NatIso.isIso_of_isIso_app _
  let e := Functor.isoWhiskerLeft (ambient) (arithmeticPullbackOpenRestriction M l).symm ≪≫
    asIso δ ≪≫ Functor.isoWhiskerRight (NatIso.prod e₁ e₂) (tensor _)
  let c := Functor.whiskerLeft (ambient) (extensionByZeroAdjunction (R := R) l).counit
  have : ∀ A, IsIso (c.app A) := fun A ↦ externalTensorCounit_isIso j k l f g rangeEq A.1 A.2
  have : IsIso c := NatIso.isIso_of_isIso_app _
  exact Functor.isoWhiskerRight e.symm (ext₀ l) ≪≫ Functor.associator _ _ _ ≪≫ asIso c ≪≫ Functor.rightUnitor _

end Immersions

variable (f : T ⟶ X) (g : T ⟶ Y) (U : X.Opens) (V : Y.Opens)
local notation "O" => (f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V : T.Opens)
local notation "a" => f.resLE U (O) inf_le_left
local notation "b" => g.resLE V (O) inf_le_right
local notation "K" F:arg G:arg => (pb f).obj ((ext₀ U.ι).obj F) ⊗ (pb g).obj ((ext₀ V.ι).obj G)

local notation "leftAmbient" => (ext₀ U.ι) ⋙ (pb f)
local notation "rightAmbient" => (ext₀ V.ι) ⋙ (pb g)
local notation "ambient" => (leftAmbient).prod (rightAmbient) ⋙ tensor _
local notation "inside" => (pb (a)).prod (pb (b)) ⋙ tensor _
/-- The comparison for the intersection of the preimages of two opens. -/
def extensionByZeroExternalTensorNat : (inside) ⋙ (ext₀ (O).ι) ≅ (ambient) :=
  extensionByZeroExternalTensorOfSquares U.ι V.ι (O).ι f g (a) (b)
    (f.resLE_comp_ι inf_le_left).symm (g.resLE_comp_ι inf_le_right).symm
    (by simp only [Scheme.Opens.range_ι]; rfl)

/-- All cohomological degrees on the chosen product compactification can use the
tensor of the two zero extensions as coefficients. -/
def externalTensorCompactCohomology (F : ModSheaf U.toScheme R) (G : ModSheaf V.toScheme R) (q : ℕ) :
    compactCohomology (O).ι ((pb (a)).obj F ⊗ (pb (b)).obj G) q ≃+
      Sheaf.H.{0} (underlyingAbelian (K F G)) q :=
  ((sheafCompose T.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ q).mapIso
    ((extensionByZeroExternalTensorNat f g U V).app (F,G))).addCommGroupIsoToAddEquiv

local notation "H" q:arg =>
  sheafCompose T.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} T.smallEtaleTopology q

/-- The comparison uses the given coefficient reductions in both factors and
so also identifies the projective limits of the cohomology groups. -/
def externalTensorCompactCohomologyLimit (F : ℕᵒᵖ ⥤ ModSheaf U.toScheme R)
    (G : ℕᵒᵖ ⥤ ModSheaf V.toScheme R) (q : ℕ) :
    limit (F.prod' G ⋙ ((inside) ⋙ (ext₀ (O).ι)) ⋙ H q) ≅ limit (F.prod' G ⋙ (ambient) ⋙ H q) :=
  lim.mapIso (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (extensionByZeroExternalTensorNat f g U V) (H q)))

section Product
variable {S : Scheme.{0}} (p : X ⟶ S) (q : Y ⟶ S)
local notation "p₁" => pullback.fst p q
local notation "p₂" => pullback.snd p q
local notation "Ω" => ((p₁) ⁻¹ᵁ U ⊓ (p₂) ⁻¹ᵁ V : (pullback p q).Opens)

/-- The open supporting the comparison on a product is the scheme-theoretic
fibre product of the two original opens over the original base scheme. -/
theorem externalTensorOpen_isPullback :
    IsPullback ((p₁).resLE U (Ω) inf_le_left) ((p₂).resLE V (Ω) inf_le_right) (U.ι ≫ p) (V.ι ≫ q) := by
  have hu : U ≤ p ⁻¹ᵁ (⊤ : S.Opens) := by simp
  have hv : V ≤ q ⁻¹ᵁ (⊤ : S.Opens) := by simp
  have h := Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback p q) hv hu (show (Ω) = _ from rfl)
  have : IsIso (⊤ : S.Opens).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (Scheme.Opens.opensRange_ι _)
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso (⊤ : S.Opens).ι)
    (by simp) (by simp) (by simp) (by simp)
end Product

section Compactifications
variable {S : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S}
    (C : TauCeti.Compactification f) (D : TauCeti.Compactification g)
local notation "leftFactor" => (ext₀ C.j) ⋙ (pb (pullback.fst C.p D.p))
local notation "rightFactor" => (ext₀ D.j) ⋙ (pb (pullback.snd C.p D.p))
local notation "onProduct" => (pb (pullback.fst f g)).prod (pb (pullback.snd f g)) ⋙ tensor _

/-- For the actual TauCeti product compactification of two morphisms over the
same base, extension by zero intertwines the interior and ambient exterior
tensor functors, naturally in both coefficient sheaves. -/
def productCompactificationExternalTensor :
    (onProduct) ⋙ (ext₀ (C.prod D).j) ≅ (leftFactor).prod (rightFactor) ⋙ tensor _ :=
  extensionByZeroExternalTensorOfSquares C.j D.j (C.prod D).j
    (pullback.fst C.p D.p) (pullback.snd C.p D.p) (pullback.fst f g) (pullback.snd f g)
    (C.prod_j_fst D) (C.prod_j_snd D)
    (by rw [C.prod_j]; exact Scheme.Pullback.range_map ..)

/-- Compact cohomology of the exterior product on the original fibre product
can be calculated on the product of the chosen compactifications. -/
def productCompactificationCohomology (F : ModSheaf X R) (G : ModSheaf Y R) (q : ℕ) :
    compactCohomology (C.prod D).j ((onProduct).obj (F,G)) q ≃+
      Sheaf.H.{0} (underlyingAbelian ((leftFactor).obj F ⊗ (rightFactor).obj G)) q :=
  ((sheafCompose (C.prod D).Xbar.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} _ q).mapIso ((productCompactificationExternalTensor C D).app (F,G))).addCommGroupIsoToAddEquiv

end Compactifications

end DimensionGrowth.EtaleCompactSections
