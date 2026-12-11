/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumFiniteness
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumPrimeToCovers

/-! The finite-level perverse truncation problem at every prime-power
precision reduces to the same ordinary prime-field direct images. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [IsAlgClosed k] (m ℓ : ℕ) [Fact ℓ.Prime]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "π" => fourierVectorBase k m

/-- For a smooth integral e-dimensional stratum, test the constant mod-ℓ
sheaf only on its connected finite étale covers of degree prime to ℓ,
and only in ordinary direct-image degrees 1 through e−2. -/
@[expose] def SmoothStratumResidueCoverFiniteness : Prop :=
  ∀ {W : Scheme.{0}} [IsNoetherian W] [IsIntegral W] (j : W ⟶ (V)) [IsImmersion j]
    (e : ℕ) [SmoothOfRelativeDimension e (j ≫ (π))]
    (S : Scheme.{0}) (v : S ⟶ W) [IsFinite v] [Etale v] [ConnectedSpace S]
    (n : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v n], ¬ ℓ ∣ n →
    ∀ q : ℕ, 0 < q → q+2 ≤ e → IsConstructibleEtaleModule (ZMod ℓ)
      (((etaleModuleDirectImage.{0,0} (ZMod ℓ) (v ≫ j)).rightDerived q).obj (unitSheaf (X := S) ℓ))

/-- Positive ordinary direct images on the connected prime-to-ℓ covers at
residue precision suffice for each finite local system at every precision. -/
theorem smoothStratumHigherDirectImages_of_residueCovers
    (finite : SmoothStratumResidueCoverFiniteness k m ℓ) (a : ℕ) :
    SmoothStratumHigherDirectImages k m (ℓ^(a+1)) := by
  intro W _ _ j _ e _ L loc q pos high
  have : Smooth (j ≫ (π)) := SmoothOfRelativeDimension.smooth e _
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W := isNormal_of_smooth (j ≫ (π))
  apply vectorStratum_higherDirectImages_of_primeToCovers ℓ k m j a (e-2) _ L loc q (by omega)
  intro S v _ _ _ n _ nd i positive bound
  exact finite j e S v n nd i positive (by omega)

/-- A single ordinary prime-field test, independent of the precision, gives
the distinguished middle-perverse truncations on affine m-space for every
positive ℓ-power precision. -/
theorem hasVectorPerverseTruncations_of_smoothStratumResidueCovers (hi : IsUnit (ℓ : k))
    (finite : SmoothStratumResidueCoverFiniteness k m ℓ) (a : ℕ) :
    HasVectorPerverseTruncations k m (ZMod (ℓ^(a+1))) :=
  hasVectorPerverseTruncations_of_smoothDirectImages k m _ (by simpa using hi.pow (a+1))
    (smoothStratumHigherDirectImages_of_residueCovers k m ℓ finite a)

end DimensionGrowth.Fourier
