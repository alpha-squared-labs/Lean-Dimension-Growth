/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineOrientationTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineOrientationFrobenius

/-! The affine-line orientation in multiplier elimination, with its integral
coefficient tower and the geometric Frobenius at a finite field. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (Ω : Type) [Field Ω] [Algebra L Ω]
    (j : CompactificationOf (Over.mk (affineLineStructureMap L)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "I₂" => Ideal.span ({(2 : O)} : Set (O))
local notation "D" => orientationCoefficients (I₂)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ n
local notation "line" => affineLineStructureMap L
local notation "Γ" R:arg => etaleModuleGlobalSections.{0,0} R (Spec (.of Ω))

/-- At each precision the geometric stalk of the multiplier factor realizes
the corresponding object of the top compact cohomology tower. -/
def multiplierTop_orientationStalk [IsAlgClosed Ω] (n : ℕ) :
    (ModuleCat.restrictScalars.{1} (Ideal.Quotient.mk ((I₂)^n))).obj
      ((Γ (Rₙ n)).obj ((etaleModuleInverseImage.{0,0} (Rₙ n) (Spec.algebraMap L Ω)).obj
        (multiplierTopFactor ι ψ L n j))) ≅
    ((D) ⋙ affineConstantCohomology L Ω j (O) 2).obj (op n) := by
  have : LocallyOfFiniteType (line) := locallyOfFiniteType_specPolynomial L
  let g := Stacks.Frobenius.specAlgebraMap L Ω
  let X := Spec (.of (Polynomial L))
  let F := 𝟙_ (EtaleModules.{0,0} (Rₙ n) X)
  let K := (derivedLowerShriek.{0,0} (line) j (Rₙ n)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj F)
  let e := (Γ (Rₙ n)).mapIso (etaleModuleInverseImageHomologyIso (Rₙ n) g K 2) ≪≫
    (etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed Ω (Rₙ n) _ 2).symm ≪≫
    derivedLowerShriekSingleStalkIso (Rₙ n) (line) j Ω F 2 ≪≫
    (compactSupportSheafCohomology (Rₙ n) (line) j Ω 2).mapIso
      (Stacks.Cohomology.GlobalSections.tensorUnitIsoConstantModuleSheaf (Rₙ n) X.smallEtaleTopology)
  exact (ModuleCat.restrictScalars.{1} (Ideal.Quotient.mk ((I₂)^n))).mapIso e ≪≫
    affineConstantCohomologyRestriction L Ω j _ _ 2

/-- A geometric trivialization of the sheaf itself obtained from the
same compatible orientation at every precision. -/
def multiplierTop_orientedUnit [IsAlgClosed Ω] (odd : ringChar k ≠ 2) (n : ℕ) :
    (etaleModuleInverseImage.{0,0} (Rₙ n) (Spec.algebraMap L Ω)).obj (multiplierTopFactor ι ψ L n j) ≅
      𝟙_ (EtaleModules.{0,0} (Rₙ n) (Spec (.of Ω))) := by
  let X := Spec (.of Ω)
  let T := (etaleModuleInverseImage.{0,0} (Rₙ n) (Spec.algebraMap L Ω)).obj (multiplierTopFactor ι ψ L n j)
  let Dₙ := ModuleCat.of (Rₙ n) (ULift.{1} (Rₙ n))
  let e := multiplierTop_orientationStalk ι ψ L Ω j n ≪≫
    (multiplierOrientationTowerIso L Ω j ι ψ odd).symm.app (op n)
  let l : (Γ (Rₙ n)).obj T ≃ₗ[Rₙ n] Dₙ :=
    { e.toLinearEquiv.toAddEquiv with
      map_smul' := fun a x ↦ by
        obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective a
        exact e.toLinearEquiv.map_smul c x }
  have : HasLimitsOfSize.{0,0} (ModuleCat.{1} (Rₙ n)) := ModuleCat.hasLimitsOfSize.{0,0,1}
  have : HasSheafify X.smallEtaleTopology (ModuleCat.{1} (Rₙ n)) := hasSheafifyEtale.{0,0} X (Rₙ n)
  have := isEquivalence_globalSections_of_isSepClosed Ω (ModuleCat.{1} (Rₙ n))
  let adj := constantSheafΓAdj X.smallEtaleTopology (ModuleCat.{1} (Rₙ n))
  have := adj.isEquivalence_left_of_isEquivalence_right
  exact (asIso (adj.counit.app T)).symm ≪≫ (constantSheaf X.smallEtaleTopology _).mapIso l.toModuleIso ≪≫
    (etaleModuleTensorUnitIso (Rₙ n) X).symm

variable [IsAlgClosure L Ω] (p b : ℕ) [Fact p.Prime] [CharP L p] (card : Fintype.card L = p^b)
local notation "Fr" R:arg => compactSupportSheafFrobenius R (line) j Ω p b card 2

/-- On the entire tower the geometric Frobenius is multiplication by the
cardinality of the finite field, the action on the inverse Tate twist. -/
theorem multiplierOrientation_frobenius (odd : ringChar k ≠ 2) :
    Functor.whiskerLeft (D) (Functor.whiskerLeft (affineLineConstantSheaf L (O)) (Fr (O))) =
      Fintype.card L • 𝟙 _ := by
  apply NatTrans.ext
  funext i
  let n := i.unop
  let Q := Rₙ n
  let M := ModuleCat.of Q (ULift.{1} Q)
  let ρ : ZMod (2^n) →+* Q := (orderLevelMap ι ψ n).comp (algebraMap _ (Level k n))
  let N := (ModuleCat.restrictScalars.{1} ρ).obj M
  have : Finite N := inferInstanceAs (Finite (ULift.{1} (Rₙ n)))
  have twoL : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k L)).mpr (Ring.two_ne_zero odd)
  have two : (2 : Ω) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap L Ω)).mpr twoL
  have hm : IsUnit (↑(2^n : ℕ) : Ω) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using two.isUnit.pow n
  have h := affineOrientation_zmodFrobenius L Ω j p b card (2^n) hm N
  have hQ := (affineOrientation_restrict_scalar_iff L Ω j p b card ρ M _).mpr h
  exact (affineOrientation_restrict_scalar_iff L Ω j p b card (Ideal.Quotient.mk ((I₂)^n)) M _).mp hQ

local instance {A : Type} [CommRing A] : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{1} A) :=
  (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R := A)).has_limits_of_shape ℕᵒᵖ

/-- A compatible choice of basis also identifies the inverse limits. -/
def multiplierOrientationLimitIso [IsAlgClosed Ω] (odd : ringChar k ≠ 2) :
    (lim.{0,0,1,2} (J := ℕᵒᵖ) (C := ModuleCat.{1} (O))).obj (D) ≅
      (lim.{0,0,1,2} (J := ℕᵒᵖ) (C := ModuleCat.{1} (O))).obj ((D) ⋙ affineConstantCohomology L Ω j (O) 2) :=
  lim.{0,0,1,2}.mapIso (multiplierOrientationTowerIso L Ω j ι ψ odd)

end DimensionGrowth.BettiPhaseGraph
