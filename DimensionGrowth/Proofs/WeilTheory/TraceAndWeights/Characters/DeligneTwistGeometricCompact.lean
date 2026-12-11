/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneTwistGeometricSheaves
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportExtNaturality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerWeights
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification

/-! The translated covers have isomorphic compact groups on one arithmetic
compactification of their common affine base. Naturality in the
coefficient modules compares the towers before rationalization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
open scoped TensorProduct
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Compact
variable (E Ω R : Type) [Field E] [Fintype E] [Field Ω] [Algebra E Ω] [CommRing R] [Algebra E R]
variable (J : CompactificationOf (Over.mk (Spec.algebraMap E R)))

def affineGeometricCompactOpen :
    Spec (.of (Ω ⊗[E] R)) ⟶ pullback J.toBase (specAlgebraMap E Ω) := by
  apply (IsPullback.of_hasPullback J.toBase (specAlgebraMap E Ω)).lift
    (affineScalarProjection E Ω R ≫ J.immersion) (Spec.algebraMap Ω (Ω ⊗[E] R))
  rw [Category.assoc,J.immersion_toBase]
  exact (affineGeometricSquare E Ω R).w

local notation "πR" => affineScalarProjection E Ω R
local notation "fR" => Spec.algebraMap E R
local notation "πJ" => pullback.fst J.toBase (specAlgebraMap E Ω)
local notation "openΩ" => affineGeometricCompactOpen E Ω R J

omit [Fintype E] in
theorem affineGeometricCompactOpen_square : IsPullback (πR) (openΩ) J.immersion (πJ) := by
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback J.toBase (specAlgebraMap E Ω))
  · rw [J.immersion_toBase]
    unfold affineGeometricCompactOpen
    rw [IsPullback.lift_snd]
    exact affineGeometricSquare E Ω R
  · exact (IsPullback.lift_fst ..).symm

instance : IsOpenImmersion (openΩ) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (affineGeometricCompactOpen_square E Ω R J) inferInstance

variable (Λ : Type) [CommRing Λ] (i : ℤ)
local notation "sg" => Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0,0} Λ (Spec (.of R))) 0
local notation "H" => (sg) ⋙ compactSupportFrobeniusFunctor.{0,0} Λ (fR) J Ω ⋙ DerivedCategory.Plus.homologyFunctor _ i
local notation "Γc" => (etaleModuleGlobalSections.{0,0} Λ (pullback J.toBase (specAlgebraMap E Ω))).rightDerivedPlus i
local notation "pb" h:arg => etaleModuleInverseImage.{0,0} Λ h
local notation "sh" h:arg => etaleModuleExtensionByZero.{0,0} Λ h

/-- Cohomology of the arithmetic compactification factors through the
geometric coefficient on the affine chart in every integral degree. -/
def affineGeometricCompactFactor : (H) ≅ (pb (πR)) ⋙ (sh (openΩ)) ⋙ (Γc) := by
  let e : (H) ≅ ((sh J.immersion) ⋙ (pb (πJ))) ⋙ (Γc) := NatIso.ofComponents
    (fun M ↦ compactSupportFrobeniusSingleIso Λ (fR) J Ω M i)
    (fun h ↦ compactSupportFrobeniusSingleIso_hom_naturality Λ (fR) Ω J h i)
  exact e ≪≫ Functor.isoWhiskerRight
    (etaleModuleInverseImageExtensionByZeroIso Λ (affineGeometricCompactOpen_square E Ω R J)).symm _ ≪≫
    Functor.associator _ _ _
end Compact

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
  (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
  {R : Type} [CommRing R] [Algebra E R] (r s : R)
  [Algebra E (Alg k)] (hj : ∀ u : E, algebraMap E (Alg k) u = j u)
  (J : CompactificationOf (Over.mk (Spec.algebraMap E R))) (Λ : Type) [CommRing Λ] (i : ℤ)
local notation "Ω" => Alg k
local notation "U" => deckPairRing k r s
local notation "W" => affineDeckTwistRing j g D r s
local notation "lc" A:arg => locallyConstantCoefficient Λ (Spec (.of A))
local notation "piD" A:arg => etaleModuleDirectImage.{0,0} Λ (Spec.algebraMap R A)
local notation "f" => Spec.algebraMap E R
local notation "sg" => Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0,0} Λ (Spec (.of R))) 0
local notation "H" => (sg) ⋙ compactSupportFrobeniusFunctor.{0,0} Λ (f) J Ω ⋙ DerivedCategory.Plus.homologyFunctor _ i

def arithmeticTwist_compactFunctions : (lc U) ⋙ (piD U) ⋙ (H) ≅ (lc W) ⋙ (piD W) ⋙ (H) := by
  let comp := affineGeometricCompactFactor E Ω R J Λ i
  let eq := arithmeticTwist_geometricFunctions j g D r s hj Λ
  let Hgeom := etaleModuleExtensionByZero.{0,0} Λ (affineGeometricCompactOpen E Ω R J) ⋙
    (etaleModuleGlobalSections.{0,0} Λ (pullback J.toBase (specAlgebraMap E Ω))).rightDerivedPlus i
  let P := etaleModuleInverseImage.{0,0} Λ (affineScalarProjection E Ω R)
  let factor (A : Type) [CommRing A] [Algebra R A] :
      (lc A) ⋙ (piD A) ⋙ (H) ≅ ((lc A) ⋙ (piD A) ⋙ P) ⋙ Hgeom :=
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ comp) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator (piD A) P Hgeom).symm ≪≫
    (Functor.associator (lc A) ((piD A) ⋙ P) Hgeom).symm
  exact factor (U) ≪≫ Functor.isoWhiskerRight eq Hgeom ≪≫ (factor (W)).symm


section Dyadic
local notation "Z₂" => ℤ_[2]
local notation "tower" => EtaleSpecialization.coefficientTower 2 ⋙ ModuleCat.uliftFunctor.{1,0} (Z₂)
local notation "Hc" => compactSupportSheafCohomology (Z₂) (f) J Ω i
local notation "C" A:arg => locallyConstantCoefficient (Z₂) (Spec (.of A)) ⋙
  etaleModuleDirectImage.{0,0} (Z₂) (Spec.algebraMap R A) ⋙ (Hc)

/-- The identified finite-precision compact groups induce an isomorphism
on the rational inverse limits used for the deck action. -/
def arithmeticTwist_rationalFunctions :
    (rationalLim.{1} (ℓ := 2)).obj ((tower) ⋙ (C U)) ≅
    (rationalLim.{1} (ℓ := 2)).obj ((tower) ⋙ (C W)) :=
  (rationalLim.{1} (ℓ := 2)).mapIso (Functor.isoWhiskerLeft (tower)
    (arithmeticTwist_compactFunctions j g D r s hj J (Z₂) i))
end Dyadic

end DimensionGrowth.Deligne
