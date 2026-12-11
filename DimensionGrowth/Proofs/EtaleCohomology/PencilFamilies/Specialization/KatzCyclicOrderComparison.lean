/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperTwistedCompactTwo
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperOrderRowModel
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzFinitePadicSheafComparison
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTensor

/-! Change of coefficients on the proper rows of the Katz pencil, keeping
the module structure across the two coefficient universes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleLinearHom EtaleCompactSections EtaleSpecialization BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  Deligne.smallEtaleModuleLift_preservesSheafification
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Scalars
variable {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A)
local notation "up₀" => ModuleCat.uliftFunctor.{1,0} R
local notation "up₁" => ModuleCat.uliftFunctor.{1,0} A
local notation "E₀" => ModuleCat.extendScalars.{0,0,0} φ
local notation "E₁" => ModuleCat.extendScalars.{0,0,1} φ

/-- Scalar extension commutes with lifting the original section modules. -/
def liftedScalarExtension : (E₀) ⋙ (up₁) ≅ (up₀) ⋙ (E₁) := by
  let := φ.toAlgebra
  let V := (ModuleCat.restrictScalars.{0} φ).obj (ModuleCat.of A A)
  have : IsScalarTower R A V := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let E (M : ModuleCat.{0} R) : ((E₀) ⋙ (up₁)).obj M ≃ₗ[A] ((up₀) ⋙ (E₁)).obj M :=
    (ULift.moduleEquiv (R := A)).trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A V) (ULift.moduleEquiv (R := R)).symm)
  refine NatIso.ofComponents (fun M ↦ (E M).toModuleIso) ?_
  intro M N f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rcases x with ⟨x⟩
  let l := (((E₀) ⋙ (up₁)).map f ≫ (E N).toModuleIso.hom).hom.comp (ULift.moduleEquiv (R := A)).symm.toLinearMap
  let r := ((E M).toModuleIso.hom ≫ ((up₀) ⋙ (E₁)).map f).hom.comp (ULift.moduleEquiv (R := A)).symm.toLinearMap
  change l x = r x
  induction x using TensorProduct.inductionOn with
  | tmul a m => rfl
  | add x y hx hy => rw [l.map_add,r.map_add,hx,hy]

variable (Y : Scheme.{0})
local notation "J" => Y.smallEtaleTopology
local notation "liftS" T:arg => sheafCompose (J) (ModuleCat.uliftFunctor.{1,0} T)

def liftedCoefficientExtension (F : ModSheaf Y R) :
    (liftS A).obj ((extendCoeff Y φ).obj F) ≅
      (etaleModuleExtendScalars φ Y).obj ((liftS R).obj F) := by
  let e := (sheafComposeNatIso (J) (up₁) (sheafificationAdjunction (J) (ModuleCat.{0} A))
    (sheafificationAdjunction (J) (ModuleCat.{1} A))).symm.app (F.obj ⋙ (E₀))
  exact e ≪≫ (presheafToSheaf (J) (ModuleCat.{1} A)).mapIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F.obj (liftedScalarExtension φ) ≪≫ (Functor.associator _ _ _).symm)
end Scalars

end DimensionGrowth.Katz.ProjectivePencil
