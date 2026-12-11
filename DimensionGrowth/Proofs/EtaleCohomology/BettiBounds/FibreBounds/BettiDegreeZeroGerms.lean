/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryCoordinates
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagram
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionGerms

/-! Natural module-valued degree-zero germ coordinates on finite support.
The maps to stalks commute with the arrows of any coefficient diagram. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R Ω I : Type} [CommRing R] [Field Ω] [IsSepClosed Ω] {X : Scheme.{0}}
set_option quotPrecheck false
local notation "M" => ModuleCat.{0} R
local notation "H" => fourierModuleCohomologyFunctor X R 0
variable (p : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale p

/-- Evaluate a module cohomology class in degree zero at a geometric point. -/
def bettiDegreeZeroGerm : H ⟶ (Φ).sheafFiber where
  app F := ModuleCat.ofHom (X := (H).obj F) (Y := ((Φ).sheafFiber (A := M)).obj F) {
    toFun := fun x ↦ globalSectionGerm F p (Sheaf.H.equiv₀ (underlyingAbelian F) (sectionTerminal X) x)
    map_add' := fun x y ↦ ((globalSectionGerm F p).hom.toAddMonoidHom.comp
      (Sheaf.H.equiv₀ (underlyingAbelian F) (sectionTerminal X)).toAddMonoidHom).map_add x y
    map_smul' := fun a x ↦ by
      change globalSectionGerm F p (Sheaf.H.equiv₀ _ _ (Sheaf.H.map (coefficientEnd F a).asHom 0 x)) = _
      rw [← Sheaf.H.equiv₀_naturality]
      exact (globalSectionGerm F p).hom.map_smul a _ }
  naturality {F G} f := by
    ext x
    let m := (sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0})).map f
    change globalSectionGerm G p (Sheaf.H.equiv₀ _ _ (Sheaf.H.map m 0 x)) = _
    rw [← Sheaf.H.equiv₀_naturality]
    exact (ConcreteCategory.congr_hom ((Φ).toPresheafFiber_naturality f.hom
      (baseObject X) (Over.homMk p (Category.comp_id _))) (Sheaf.H.equiv₀ _ (sectionTerminal X) x)).symm

variable (points : I → (Spec (.of Ω) ⟶ X)) [Finite I] [∀ i, IsClosedImmersion (points i)]
local notation "P" i:arg => Scheme.pointSmallEtale (points i)

/-- The module-valued germs of a class on a finite closed support are
independent coordinates, with their original coefficient actions. -/
theorem bettiDegreeZeroGerms_bijective (F : Sheaf X.smallEtaleTopology M)
    (distinct : Function.Injective fun i ↦ points i default)
    (supp : ∀ x : X, (∀ i, x ≠ points i default) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) :
    Function.Bijective (fun x : (H).obj F ↦ fun i ↦ (bettiDegreeZeroGerm (R := R) (points i)).app F x) := by
  let U := forget₂ M AddCommGrpCat.{0}
  have off (x : X) (outside : ∀ i, x ≠ points i default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (underlyingAbelian F)) :=
    (U.map_isZero (supp x outside)).of_iso (((Scheme.pointSmallEtale (geometricPoint x)).sheafFiberCompIso U).app F)
  let e := finitePunctureGlobalGerms points (underlyingAbelian F) distinct off
  let E (i : I) := (((P i).sheafFiberCompIso U).app F).addCommGroupIsoToAddEquiv
  have eq (x : (H).obj F) (i : I) : (bettiDegreeZeroGerm (R := R) (points i)).app F x = E i (e x i) := by
    exact (ConcreteCategory.congr_hom ((P i).toPresheafFiber_presheafFiberCompIso_hom_app U
      (baseObject X) (Over.homMk (points i) (Category.comp_id _)) F.obj)
      (Sheaf.H.equiv₀ _ (sectionTerminal X) x)).symm
  exact (show (fun x : (H).obj F ↦ fun i ↦ (bettiDegreeZeroGerm (R := R) (points i)).app F x) =
    (Equiv.piCongrRight (fun i ↦ (E i).toEquiv)) ∘ e from funext fun x ↦ funext (eq x)) ▸
    (Equiv.piCongrRight (fun i ↦ (E i).toEquiv)).bijective.comp e.bijective

end DimensionGrowth
