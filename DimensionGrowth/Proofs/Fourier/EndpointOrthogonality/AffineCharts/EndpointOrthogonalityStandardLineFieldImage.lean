/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineFieldCoordinates
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteCharacterVanishing
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricModuleFibre
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleParameterHigherImage

/-! The normalized nontrivial finite character on the full affine line over a
geometric field has zero compact higher direct image in every degree for its
standard projective compactification. The same holds over an étale parameter algebra. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K k : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] [Field k] [Fintype k] [Algebra k K]
  {Λ : Type} [Field Λ] [Finite Λ] [CharP Λ 2] (ψ : AddChar k Λ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "T" => standardLineProjectiveCompactification K
local notation "L" A:arg => characterSheaf (X : Polynomial A) (finiteEtale_fibre k (Polynomial A) X).1 ψ
include odd nt

/-- Vanishing of the actual compact cohomology of the polynomial line with
its normalized character over the finite coefficient field. -/
theorem standardLineProjective_compact_vanish (d : ℕ) :
    Subsingleton (compactCohomology (T).j (L K) d) := by
  have van := affineFiniteCharacter_vanish K k ψ odd nt d
  let e := standardLine_one_compactCohomology K ψ d
  exact ⟨fun x y ↦ e.symm.injective (van.elim _ _)⟩

/-- The scalar input of the standard-line comparison holds in every degree
for the indicated explicit proper line over the geometric base. -/
theorem standardLineProjective_higher_isZero (d : ℕ) :
    IsZero (((EtaleBaseChange.push (T).p Λ).rightDerived d).obj
      ((extensionByZero (T).j Λ).obj (L K))) :=
  geometricModuleHigher_isZero (T).p _ d (standardLineProjective_compact_vanish K k ψ odd nt d)

variable (S : Type) [CommRing S] [Nontrivial S] [Algebra K S] [Algebra k S] [IsScalarTower k K S]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "W" => standardLineBaseCompactification K S (T)

/-- For an arbitrary parameter algebra, the only remaining condition for
vanishing is surjectivity of the actual proper-square base-change map. -/
theorem standardLineProjective_relative_zero_iff_epi (d : ℕ) :
    IsZero (((EtaleBaseChange.push (W).p Λ).rightDerived d).obj
      ((extensionByZero (W).j Λ).obj (L S))) ↔
      Epi (standardLineHigherComparison K S (T) ψ d) :=
  standardLineHigher_zero_iff_epi K S (T) ψ d
    (standardLineProjective_higher_isZero K k ψ odd nt d)

/-- Every étale parameter change has zero higher compact images for its
pullback of the same projective model. -/
theorem standardLineProjective_etaleHigher_isZero [Etale (g)] (d : ℕ) :
    IsZero (((EtaleBaseChange.push (W).p Λ).rightDerived d).obj
      ((extensionByZero (W).j Λ).obj (L S))) :=
  ((arithmeticPullback (g) (ModuleCat.{0} Λ)).map_isZero
    (standardLineProjective_higher_isZero K k ψ odd nt d)).of_iso
      (standardLineHigherEtaleIso K S (T) ψ d).symm

/-- The original derived base-change morphism of the standard line is an
isomorphism over every étale parameter algebra, in every degree. -/
theorem standardLineProjective_comparison_isIso [Etale (g)] (d : ℕ) :
    IsIso (standardLineHigherComparison K S (T) ψ d) :=
  standardLineHigherComparison_isIso_of_etale K S (T) ψ d
    (standardLineProjective_higher_isZero K k ψ odd nt d)

end DimensionGrowth.EndpointOrthogonality
