/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineHigherUniverse
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzAdicTraitFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModulesConstantRing

/-! The cyclic coefficient sheaf of a proper pencil and the original
ℓ-adic module tower give the same higher direct image as abelian sheaves,
before taking any geometric stalk. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleSpecialization EtaleCompactSections EtaleSiteComparison
attribute [local instance] moduleCat_hasLimitsOfSize EndpointOrthogonality.largeSheafify EndpointOrthogonality.largeInjectives EndpointOrthogonality.liftSheafification
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{0}} (f : X ⟶ Y) (i n : ℕ)
local notation "M" => ModuleCat.{0} ℤ_[ℓ]
local notation "Ab" => AddCommGrpCat.{1}
local notation "m" => ℓ^(n+1)
local notation "Λ" => ZMod (m)
local notation "N" => (coefficientTower ℓ).obj (op n)
local notation "F" => (constantSheaf X.smallEtaleTopology (M)).obj (N)
local notation "liftAb" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) AddCommGrpCat.uliftFunctor.{1,0}
local notation "D" => (directImageTower ℓ f i).obj (op n)
local notation "T" => ((etaleAbelianDirectImage.{0,0} f).rightDerived i).obj
  ((constantSheaf X.smallEtaleTopology (Ab)).obj (AddCommGrpCat.of (ULift.{1} (Λ))))

/-- The comparison in the coefficient universe of Stacks respects the
original degree, precision and coefficient quotient. -/
def directImageTower_cyclicIso :
    (liftAb Y).obj (underlyingAbelian (D)) ≅ (T) := by
  let A := etaleAbelianDirectImage.{0,0} f
  let C := constantSheaf X.smallEtaleTopology (Ab)
  let U := AddCommGrpCat.uliftFunctor.{1,0}
  let residue : AddCommGrpCat.of (N) ≅ AddCommGrpCat.of (Λ) := (coefficientTowerResidue ℓ n).toAddCommGrpIso
  let e := U.mapIso residue
  let constantIso := (liftAb X).mapIso (constantUnderlyingAbelian (X := X) (N)) ≪≫
    (constantCommuteCompose X.smallEtaleTopology U).app _ ≪≫ C.mapIso e
  exact (liftAb Y).mapIso (EndpointOrthogonality.moduleHigherUnderlyingIso f (F) i) ≪≫
    (EndpointOrthogonality.smallEtaleHigherCoefficientLift f i).app (underlyingAbelian (F)) ≪≫
    (A.rightDerived i).mapIso constantIso

end DimensionGrowth.Katz
