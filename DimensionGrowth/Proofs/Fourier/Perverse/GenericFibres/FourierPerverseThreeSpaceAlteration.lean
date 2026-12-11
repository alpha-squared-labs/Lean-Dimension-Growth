/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericAlteration
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerversePrimeToCovers
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.Alteration
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedRelativeDimension
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal
import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineQuasiFinite
import Mathlib.AlgebraicGeometry.Noetherian

/-! Reduction of the original three-dimensional middle-perverse truncations to
smooth alterations of the actual normalization of a connected finite étale cover.
No prescribed boundary divisor, degree, or open in the alteration data is needed. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
local notation "V" m:arg => Spec (.of (MvPolynomial (Fin m) k))
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

/-- Existence of an alteration in the sense of Stacks Tag 0AB0 with regular source. -/
def HasRegularAlteration (N : Scheme.{0}) : Prop :=
  ∃ intN : IsIntegral N, ∃ (X : Scheme.{0}) (b : X ⟶ N),
    @AlgebraicGeometry.IsAlteration X N intN b ∧ IsRegular X

include hi in
/-- For a connected finite étale cover of any nonempty open in affine
space, a smooth alteration of its canonical finite normalization suffices
for constructibility of the ordinary R¹ with constant residue coefficients. -/
theorem vectorOpen_coverFirstResidue_of_normalizationAlteration (m : ℕ) (W : (V m).Opens)
    {S : Scheme.{0}} [ConnectedSpace S] (v : S ⟶ W.toScheme) [IsFinite v] [Etale v]
    (alt : HasRegularAlteration (v ≫ W.ι).normalization) :
    IsConstructibleEtaleModule (Λ) (((D (v ≫ W.ι)).rightDerived 1).obj (E S)) := by
  let j := v ≫ W.ι
  have : IsNormal (V m) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  have : IsNormal S := isNormal_of_smooth v
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNoetherian S := ⟨⟩
  have : IsIntegral S := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  let p := fourierVectorBase k m
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsNormal j.normalization := isNormal_normalization j (finite_irreducibleComponents_of_isCompact _)
  have : IsFinite j.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType_over_field k p (j ≫ p) j rfl
  have : IsOpenImmersion j.toNormalization := (isOpenImmersion_toNormalization_and_isIntegralHom_fromNormalization j).1
  obtain ⟨intN,X,b,⟨pr,dom,intX,O,no,fo⟩,reg⟩ := alt
  let q := b ≫ j.fromNormalization ≫ p
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (b ≫ j.fromNormalization ≫ p))
  have : Smooth q := smooth_of_isRegular_over_perfectField q reg
  obtain ⟨n,sm⟩ := exists_smoothOfRelativeDimension_of_connectedSpace q
  have fin : ∃ O : j.normalization.Opens, (O : Set j.normalization).Nonempty ∧ IsFinite (b ∣_ O) :=
    ⟨O,Set.nonempty_coe_sort.mp no,fo⟩
  have h := finiteModel_open_firstResidue_of_smoothAlteration ℓ k m hi j.toNormalization j.fromNormalization
    b fin q n
  rwa [Scheme.Hom.toNormalization_fromNormalization] at h

include hi in
/-- The full original truncation contract in dimension three, at all finite
prime-power precisions, follows from smooth alterations of just the canonical
normalizations corresponding to connected prime-to-ℓ covers of principal opens. -/
theorem hasThreeSpacePerverseTruncations_of_primeToNormalizationAlterations
    (alt : ∀ (g : MvPolynomial (Fin 3) k), g ≠ 0 → ∀ (S : Scheme.{0})
      (v : S ⟶ (Scheme.Opens.toScheme (X:=(V 3)) (PrimeSpectrum.basicOpen g))) [IsFinite v]
      [Etale v] [ConnectedSpace S] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d], ¬ ℓ ∣ d →
      HasRegularAlteration (v ≫ Scheme.Opens.ι (X:=(V 3)) (PrimeSpectrum.basicOpen g)).normalization)
    (a : ℕ) : HasVectorPerverseTruncations k 3 (ZMod (ℓ^(a+1))) := by
  apply hasThreeSpacePerverseTruncations_of_basicPrimeToCovers ℓ k hi _ a
  intro g nz S v _ _ _ d _ nd
  exact vectorOpen_coverFirstResidue_of_normalizationAlteration k ℓ hi 3 _ v (alt g nz S v d nd)

end DimensionGrowth.Fourier
