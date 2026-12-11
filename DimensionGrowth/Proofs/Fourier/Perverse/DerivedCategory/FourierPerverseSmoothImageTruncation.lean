/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSmoothImageInduction
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseTruncationCoverCriterion
import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericAlteration
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

/-! The source dimensions and ordinary degrees needed from smooth direct-image
finiteness to construct the middle-perverse truncations on affine space. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] (m ℓ : ℕ) [Fact ℓ.Prime]
local notation "V" n:arg => Spec (.of (MvPolynomial (Fin n) k))
local notation "p" n:arg => fourierVectorBase k n
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

/-- A nonempty smooth locally closed stratum of affine m-space has relative dimension at most m. -/
theorem vectorSmoothStratum_dimension_le {W : Scheme.{0}} [Nonempty W] (j : W ⟶ (V m)) [IsImmersion j]
    (e : ℕ) [SmoothOfRelativeDimension e (j ≫ (p m))] : e ≤ m := by
  have h := j.isEmbedding.isInducing.topologicalKrullDim_le
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field e (j ≫ (p m))] at h
  change (e : WithBot ℕ∞) ≤ topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin m) k)) at h
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at h
  exact_mod_cast h

/-- A single smooth finite model suffices in degree one for this particular
smooth quasi-finite source. No other covering model is required. -/
theorem vectorStratum_firstResidue_of_singleFiniteModel [IsAlgClosed k] (hi : IsUnit (ℓ : k))
    {S : Scheme.{0}} [IsNoetherian S] [IsIntegral S] [IsNormal S]
    (f : S ⟶ (V m)) [IsSeparated f] [LocallyQuasiFinite f] [LocallyOfFiniteType f] [QuasiCompact f]
    {cap : ℕ} (model : HasSmoothProperFiniteModel k (p m) f cap) :
    IsConstructibleEtaleModule (Λ) (((D f).rightDerived 1).obj (E S)) := by
  obtain ⟨U,T,X,s,v,t,π,_,_,_,_,_,_,_,fac,n,_,_⟩ := model
  exact stratum_firstResidue_of_genericFiniteModel ℓ k m hi f s v t π fac (π ≫ (p m)) n

variable [IsAlgClosed k] (hi : IsUnit (ℓ : k))

include hi in
/-- Smooth residue-image finiteness supplies truncations using only positive
degrees q with q+2 ≤ e ≤ m. At q=1 the input can instead give a model for
the individual connected prime-to-ℓ cover of that stratum. -/
theorem hasVectorPerverseTruncations_of_coverModels_or_smoothImageDegrees
    (test : ∀ {W : Scheme.{0}} [IsNoetherian W] [IsIntegral W] (j : W ⟶ (V m)) [IsImmersion j]
      (e : ℕ) [SmoothOfRelativeDimension e (j ≫ (p m))], e ≤ m →
      ∀ (S : Scheme.{0}) (v : S ⟶ W) [IsFinite v] [Etale v] [ConnectedSpace S]
        (n : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v n], ¬ ℓ ∣ n →
      ∀ q : ℕ, 0 < q → q+2 ≤ e →
        SmoothResidueImageDegree k (p m) ℓ e q ∨
          (q=1 ∧ ∃ cap, HasSmoothProperFiniteModel k (p m) (v ≫ j) cap))
    (a : ℕ) : HasVectorPerverseTruncations k m (ZMod (ℓ^(a+1))) := by
  apply hasVectorPerverseTruncations_of_smoothStratumResidueCovers k m ℓ hi _ a
  intro W _ _ j _ e _ S v _ _ _ n _ nd q pos bound
  have : Smooth (j ≫ (p m)) := SmoothOfRelativeDimension.smooth e _
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W := isNormal_of_smooth (j ≫ (p m))
  have : IsNormal S := isNormal_of_smooth v
  have : IsLocallyNoetherian W := IsNoetherian.toIsLocallyNoetherian
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian v
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNoetherian S := ⟨⟩
  have : IsIntegral S := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  have : SmoothOfRelativeDimension e ((v ≫ j) ≫ (p m)) := by rw [Category.assoc,← zero_add e]; infer_instance
  rcases test j e (vectorSmoothStratum_dimension_le k m j e) S v n nd q pos bound with fin | ⟨rfl,cap,model⟩
  · exact fin (v ≫ j) e le_rfl
  · exact vectorStratum_firstResidue_of_singleFiniteModel k m ℓ hi (v ≫ j) model

include hi in
/-- Only the nonempty ordinary degree window 1 through m−2 enters the
truncation, independently of the positive ℓ-power precision. -/
theorem hasVectorPerverseTruncations_of_smoothImageDegrees
    (finite : ∀ q : ℕ, 0 < q → q+2 ≤ m → SmoothResidueImageDegree k (p m) ℓ m q)
    (a : ℕ) : HasVectorPerverseTruncations k m (ZMod (ℓ^(a+1))) := by
  apply hasVectorPerverseTruncations_of_coverModels_or_smoothImageDegrees k m ℓ hi _ a
  intro W _ _ j _ e _ em S v _ _ _ n _ nd q pos bound
  left
  intro T _ _ f _ d _ de
  exact finite q pos (by omega) f d (de.trans em)

include hi in
/-- Smooth proper finite models of dimension at most m give all finite-level
perverse truncations in affine m-space. -/
theorem hasVectorPerverseTruncations_of_smoothProperFiniteModels
    (models : ∀ {S : Scheme.{0}} [IsIntegral S] [IsNoetherian S] (f : S ⟶ (V m)) [IsSeparated f]
      (n : ℕ) [SmoothOfRelativeDimension n (f ≫ (p m))], n ≤ m → HasSmoothProperFiniteModel k (p m) f m)
    (a : ℕ) : HasVectorPerverseTruncations k m (ZMod (ℓ^(a+1))) := by
  have : LocallyOfFiniteType (p m) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact hasVectorPerverseTruncations_of_smoothImageDegrees k m ℓ hi
    (fun q _ _ ↦ smoothResidueImageDegree_of_finiteModels k (p m) ℓ hi m models q) a

include hi in
/-- For m ≤ 2 the positive ordinary-degree window is empty. -/
theorem hasVectorPerverseTruncations_of_dimension_le_two (hm : m ≤ 2) (a : ℕ) :
    HasVectorPerverseTruncations k m (ZMod (ℓ^(a+1))) :=
  hasVectorPerverseTruncations_of_smoothImageDegrees k m ℓ hi (fun q pos bound ↦ by omega) a

include hi in
/-- In affine three-space only the connected prime-to-ℓ covers of nonempty
principal opens need smooth finite models. Their individual cap may vary,
and the models involve no lower-dimensional direct-image hypotheses. -/
theorem hasThreeSpacePerverseTruncations_of_basicOpenSmoothFiniteModels
    (models : ∀ (g : MvPolynomial (Fin 3) k), g ≠ 0 → ∀ (S : Scheme.{0})
      (v : S ⟶ (Scheme.Opens.toScheme (X := (V 3)) (PrimeSpectrum.basicOpen g)))
      [IsFinite v] [Etale v] [ConnectedSpace S] (n : ℕ)
      [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v n], ¬ ℓ ∣ n →
      ∃ cap, HasSmoothProperFiniteModel k (p 3)
        (v ≫ Scheme.Opens.ι (X := (V 3)) (PrimeSpectrum.basicOpen g)) cap)
    (a : ℕ) : HasVectorPerverseTruncations k 3 (ZMod (ℓ^(a+1))) := by
  apply hasThreeSpacePerverseTruncations_of_basicPrimeToCovers ℓ k hi _ a
  intro g nz S v _ _ _ n _ nd
  let O : (V 3).Opens := PrimeSpectrum.basicOpen g
  have : IsNormal (V 3) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal O.toScheme := isNormal_of_smooth O.ι
  have : IsNormal S := isNormal_of_smooth v
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (v ≫ O.ι)
  have : CompactSpace O.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNoetherian S := ⟨⟩
  have : IsIntegral S := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  obtain ⟨cap,model⟩ := models g nz S v n nd
  exact vectorStratum_firstResidue_of_singleFiniteModel k 3 ℓ hi (v ≫ O.ι) model

end DimensionGrowth.Fourier
