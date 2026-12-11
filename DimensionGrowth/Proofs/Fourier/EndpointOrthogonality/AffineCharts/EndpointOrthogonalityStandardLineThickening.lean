/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineFieldImage
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitThickeningBaseChange
public import Mathlib.RingTheory.HopkinsLevitzki

/-! The normalized line has vanishing higher direct images over any augmented
parameter algebra with nil augmentation ideal. This includes arbitrary finite
dimensional local algebras over the algebraically closed base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section General
variable (K S : Type) [CommRing K] [CommRing S] [Algebra K S]
  (ε : S →ₐ[K] K) (nil : RingHom.ker ε.toRingHom ≤ nilradical S)
local notation "j₀" => Spec.map (CommRingCat.ofHom ε.toRingHom)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K S))

theorem nilAugmentation_closed : IsClosedImmersion (j₀) :=
  IsClosedImmersion.spec_of_surjective _ fun r ↦ ⟨algebraMap K S r, ε.commutes r⟩

include nil in
theorem nilAugmentation_surjective : Surjective (j₀) := by
  constructor
  intro x
  change x ∈ Set.range (PrimeSpectrum.comap ε.toRingHom)
  rw [range_comap_of_surjective K ε.toRingHom (fun r ↦ ⟨algebraMap K S r,ε.commutes r⟩)]
  exact nil.trans (nilradical_le_prime x.asIdeal)

theorem nilAugmentation_section : (j₀) ≫ (g) = 𝟙 _ := by
  rw [← Spec.map_comp,← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ε.commutes))

variable [Nontrivial K] [Nontrivial S] {k Λ : Type} [Field k] [Fintype k] [Algebra k K]
  [Algebra k S] [IsScalarTower k K S] [CommRing Λ]
local notation "π" A:arg => Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))
variable (T : TauCeti.Compactification (π K)) (ψ : AddChar k Λ)
local notation "L" A:arg => characterSheaf (X : Polynomial A) (finiteEtale_fibre k (Polynomial A) X).1 ψ
local notation "W" => standardLineBaseCompactification K S T

/-- Full comparison on a split nil thickening for any standard line compactification. -/
def standardLineNilAugmentationHigherIso (d : ℕ) :
    (arithmeticPullback (g) (ModuleCat.{0} Λ)).obj
      (((EtaleBaseChange.push T.p Λ).rightDerived d).obj ((extensionByZero T.j Λ).obj (L K))) ≅
    ((EtaleBaseChange.push (W).p Λ).rightDerived d).obj ((extensionByZero (W).j Λ).obj (L S)) := by
  letI := nilAugmentation_closed K S ε
  letI := nilAugmentation_surjective K S ε nil
  exact splitThickeningHigherIso (j₀) (g) (nilAugmentation_section K S ε) Λ T.p _ d ≪≫
    ((EtaleBaseChange.push (W).p Λ).rightDerived d).mapIso (standardLineCompactPullback K S T ψ)

end General

section Vanishing
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] (k : Type) [Field k] [Fintype k]
  [Algebra k K] {Λ : Type} [Field Λ] [Finite Λ] [CharP Λ 2]
  (ψ : AddChar k Λ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
  (S : Type) [CommRing S] [Nontrivial S] [Algebra K S] [Algebra k S] [IsScalarTower k K S]
local notation "L" A:arg => characterSheaf (X : Polynomial A) (finiteEtale_fibre k (Polynomial A) X).1 ψ
local notation "C" => standardLineProjectiveCompactification K
local notation "B" => standardLineBaseCompactification K S C
include odd nt

/-- Actual vanishing over any nil augmented parameter, including non-Noetherian algebras. -/
theorem standardLineProjective_nilHigher_isZero (ε : S →ₐ[K] K)
    (nil : RingHom.ker ε.toRingHom ≤ nilradical S) (d : ℕ) :
    IsZero (((EtaleBaseChange.push (B).p Λ).rightDerived d).obj
      ((extensionByZero (B).j Λ).obj (L S))) :=
  ((arithmeticPullback (Spec.map (CommRingCat.ofHom (algebraMap K S))) (ModuleCat.{0} Λ)).map_isZero
    (standardLineProjective_higher_isZero K k ψ odd nt d)).of_iso
      (standardLineNilAugmentationHigherIso K S ε nil C ψ d).symm

/-- The original derived base change map is an isomorphism in every degree. -/
theorem standardLineProjective_nilComparison_isIso (ε : S →ₐ[K] K)
    (nil : RingHom.ker ε.toRingHom ≤ nilradical S) (d : ℕ) :
    IsIso (standardLineHigherComparison K S C ψ d) :=
  IsZero.isIso ((arithmeticPullback (Spec.map (CommRingCat.ofHom (algebraMap K S))) (ModuleCat.{0} Λ)).map_isZero
    (standardLineProjective_higher_isZero K k ψ odd nt d))
    (standardLineProjective_nilHigher_isZero K k ψ odd nt S ε nil d) _

end Vanishing

section LocalArtin
variable (K : Type) [Field K] [IsAlgClosed K] (S : Type) [CommRing S] [Algebra K S]
  [IsLocalRing S] [FiniteDimensional K S]

theorem localArtin_nilAugmentation :
    ∃ ε : S →ₐ[K] K, RingHom.ker ε.toRingHom ≤ nilradical S := by
  let A := IsLocalRing.ResidueField S
  let m := IsScalarTower.toAlgHom K S A
  let e := RingEquiv.ofBijective (algebraMap K A) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ε : S →ₐ[K] K := { __ := e.symm.toRingHom.comp m.toRingHom, commutes' := fun r ↦
    (congrArg e.symm (m.commutes r)).trans (e.symm_apply_apply r) }
  refine ⟨ε,fun x hx ↦ ?_⟩
  let : IsArtinianRing S := .of_finite K S
  rw [Ring.KrullDimLE.nilradical_eq_maximalIdeal]
  apply (IsLocalRing.residue_eq_zero_iff x).mp
  exact e.symm.injective ((RingHom.mem_ker.mp hx).trans e.symm.map_zero.symm)

variable [NeZero (2 : K)] (k : Type) [Field k] [Fintype k] [Algebra k K]
  {Λ : Type} [Field Λ] [Finite Λ] [CharP Λ 2]
  (ψ : AddChar k Λ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
  [Algebra k S] [IsScalarTower k K S]
local notation "L" A:arg => characterSheaf (X : Polynomial A) (finiteEtale_fibre k (Polynomial A) X).1 ψ
local notation "C" => standardLineProjectiveCompactification K
local notation "B" => standardLineBaseCompactification K S C
include odd nt

/-- Every finite-dimensional local algebra over the geometric field has zero compact
higher image for the normalized nontrivial character. -/
theorem standardLineProjective_localArtinHigher_isZero (d : ℕ) :
    IsZero (((EtaleBaseChange.push (B).p Λ).rightDerived d).obj
      ((extensionByZero (B).j Λ).obj (L S))) := by
  obtain ⟨ε,hε⟩ := localArtin_nilAugmentation K S
  exact standardLineProjective_nilHigher_isZero K k ψ odd nt S ε hε d

theorem standardLineProjective_localArtinComparison_isIso (d : ℕ) :
    IsIso (standardLineHigherComparison K S C ψ d) := by
  obtain ⟨ε,hε⟩ := localArtin_nilAugmentation K S
  exact standardLineProjective_nilComparison_isIso K k ψ odd nt S ε hε d
end LocalArtin
end DimensionGrowth.EndpointOrthogonality
