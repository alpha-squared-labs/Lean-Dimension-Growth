/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleSheaf
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! The additive-character sheaf on the small étale site. On the free
module on the sections of the finite cover take the image of the
weighted sum of deck translations and sheafify. This construction works
with finite coefficient rings, without dividing by the covering degree. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Classical

namespace DimensionGrowth.ArtinSchreierTwist

variable (Λ : Type) [CommRing Λ] (S : Scheme.{0})

def freeSections : S.Etale ⥤ S.Etaleᵒᵖ ⥤ ModuleCat Λ :=
  shrinkYoneda.{0} ⋙ (Functor.whiskeringRight _ Type (ModuleCat.{0} Λ)).obj (ModuleCat.free Λ)

/-- The free module on a represented presheaf has geometric fibre the free
module on the actual geometric points, naturally in the represented object. -/
def freeFibre (Φ : (Scheme.smallEtaleTopology S).Point) :
    freeSections Λ S ⋙ Φ.presheafFiber ≅ Φ.fiber ⋙ ModuleCat.free Λ :=
  let _ : (ModuleCat.free Λ).IsLeftAdjoint := (ModuleCat.adj Λ).isLeftAdjoint
  Functor.associator shrinkYoneda.{0} _ _ ≪≫ Functor.isoWhiskerLeft _ (Φ.presheafFiberCompIso (ModuleCat.free Λ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight Φ.shrinkYonedaCompPresheafFiberIso _

private theorem fibre_smul (Φ : (Scheme.smallEtaleTopology S).Point)
    {P Q : S.Etaleᵒᵖ ⥤ ModuleCat Λ} (s : Λ) (u : P ⟶ Q) :
    Φ.presheafFiber.map (s • u) = s • Φ.presheafFiber.map u := by
  apply Φ.presheafFiber_hom_ext
  intro X x
  simp only [Φ.toPresheafFiber_naturality, NatTrans.app_smul, Linear.smul_comp, Linear.comp_smul]

private theorem fibre_sum (Φ : (Scheme.smallEtaleTopology S).Point)
    {P Q : S.Etaleᵒᵖ ⥤ ModuleCat Λ} {I : Type} [Fintype I] (u : I → (P ⟶ Q)) :
    Φ.presheafFiber.map (∑ i, u i) = ∑ i, Φ.presheafFiber.map (u i) := by
  apply Φ.presheafFiber_hom_ext
  intro X x
  simp [Preadditive.comp_sum, Preadditive.sum_comp]

variable {Λ S} {k : Type} [Field k] [Fintype k] {A : Type} [CommRing A] [Algebra k A]
  (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)

/-- The sum sends a basis section x to the weighted deck orbit of x. -/
def normEnd : (freeSections Λ _).obj (siteObject k r et) ⟶
    (freeSections Λ _).obj (siteObject k r et) :=
  ∑ a : k, ψ a • (freeSections Λ _).map (siteDeck k r et a)

/-- The small-étale sheaf of modules attached to the character. -/
def characterSheaf : Sheaf (Scheme.smallEtaleTopology (Spec (.of A))) (ModuleCat Λ) :=
  (presheafToSheaf _ _).obj (image (normEnd r et ψ))

variable (Φ : (Scheme.smallEtaleTopology (Spec (.of A))).Point)

/-- The operator on the free module on points in a site fibre. -/
def normAtPoint : (ModuleCat.free Λ).obj (Φ.fiber.obj (siteObject k r et)) ⟶
    (ModuleCat.free Λ).obj (Φ.fiber.obj (siteObject k r et)) :=
  ∑ a : k, ψ a • (ModuleCat.free Λ).map (Φ.fiber.map (siteDeck k r et a))

theorem normEnd_naturality :
    (freeFibre Λ _ Φ).hom.app (siteObject k r et) ≫ normAtPoint r et ψ Φ =
      Φ.presheafFiber.map (normEnd r et ψ) ≫ (freeFibre Λ _ Φ).hom.app (siteObject k r et) := by
  simp only [normEnd, normAtPoint, Preadditive.comp_sum, Preadditive.sum_comp, fibre_sum,
    fibre_smul, Linear.comp_smul, Linear.smul_comp]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (ψ a • ·) ((freeFibre Λ _ Φ).hom.naturality (siteDeck k r et a)).symm

/-- At every point the stalk of the character sheaf is the actual linear
range of the weighted deck orbit operator on the geometric fibre. -/
def characterSheafStalk :
    Φ.sheafFiber.obj (characterSheaf r et ψ) ≅ ModuleCat.of Λ (normAtPoint r et ψ Φ).hom.range :=
  let e := (freeFibre Λ _ Φ).app (siteObject k r et)
  (Φ.presheafToSheafCompSheafFiberIso (ModuleCat Λ)).app _ ≪≫
    (PreservesImage.iso Φ.presheafFiber (normEnd r et ψ)).symm ≪≫
    (im (C := ModuleCat Λ)).mapIso (Arrow.isoMk' _ _ e e (normEnd_naturality r et ψ Φ)) ≪≫
    ModuleCat.imageIsoRange _

end DimensionGrowth.ArtinSchreierTwist
