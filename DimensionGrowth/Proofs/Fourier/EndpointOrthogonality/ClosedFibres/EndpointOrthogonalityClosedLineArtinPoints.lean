/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineThickening
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFinitePunctureLocalization
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! Closed geometric points of a finite-dimensional parameter algebra and
reconstruction of a sheaf from its modules on these points. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K S : Type) [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S]
  [FiniteDimensional K S]
local notation "B" L:arg => Spec (.of L)
local notation "Lₓ" x:arg => Localization.AtPrime ((x : PrimeSpectrum S).asIdeal)
local notation "t" x:arg => Spec.map (CommRingCat.ofHom (algebraMap S (Lₓ x)))

include K in
omit [IsAlgClosed K] in
/-- Each local Artin factor appears as an open and closed singleton. -/
theorem closedLineArtinBranch_geometry (x : PrimeSpectrum S) :
    IsOpenImmersion (t x) ∧ IsClosedImmersion (t x) ∧ Set.range (t x) = {x} := by
  let : IsArtinianRing S := .of_finite K S
  obtain ⟨e,_,he⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (isClopen_discrete ({x} : Set (PrimeSpectrum S)))
  let : IsLocalization.Away e (Lₓ x) :=
    (PrimeSpectrum.isLocalization_away_iff_atPrime_of_basicOpen_eq_singleton he.symm).2 inferInstance
  refine ⟨IsOpenImmersion.of_isLocalization e,
    IsClosedImmersion.spec_of_surjective _ (IsArtinianRing.localization_surjective x.asIdeal.primeCompl (Lₓ x)),?_⟩
  change Set.range (PrimeSpectrum.comap (algebraMap S (Lₓ x))) = {x}
  rw [PrimeSpectrum.localization_away_comap_range (Lₓ x) e, ← he]

/-- The augmentation of the local Artin factor inducing its geometric point. -/
def closedLineArtinBranch_augmentation (x : PrimeSpectrum S) : (Lₓ x) →ₐ[K] K := by
  let : IsArtinianRing S := .of_finite K S
  let : FiniteDimensional K (Lₓ x) := Module.Finite.of_surjective (Algebra.algHom K S (Lₓ x)).toLinearMap
    (IsArtinianRing.localization_surjective x.asIdeal.primeCompl (Lₓ x))
  exact (localArtin_nilAugmentation K (Lₓ x)).choose

theorem closedLineArtinBranch_nil (x : PrimeSpectrum S) :
    RingHom.ker (closedLineArtinBranch_augmentation K S x).toRingHom ≤ nilradical (Lₓ x) := by
  let : IsArtinianRing S := .of_finite K S
  let : FiniteDimensional K (Lₓ x) := Module.Finite.of_surjective (Algebra.algHom K S (Lₓ x)).toLinearMap
    (IsArtinianRing.localization_surjective x.asIdeal.primeCompl (Lₓ x))
  exact (localArtin_nilAugmentation K (Lₓ x)).choose_spec

local notation "i" x:arg => Spec.map (CommRingCat.ofHom (closedLineArtinBranch_augmentation K S x).toRingHom)

def closedLineArtinPoint (x : PrimeSpectrum S) : B K ⟶ B S := (i x) ≫ (t x)

theorem closedLineArtinPoint_closed (x : PrimeSpectrum S) : IsClosedImmersion (closedLineArtinPoint K S x) := by
  have : IsClosedImmersion (t x) := (closedLineArtinBranch_geometry K S x).2.1
  have := nilAugmentation_closed K (Lₓ x) (closedLineArtinBranch_augmentation K S x)
  exact inferInstanceAs (IsClosedImmersion ((i x) ≫ (t x)))

theorem closedLineArtinPoint_image (x : PrimeSpectrum S) : closedLineArtinPoint K S x default = x := by
  apply Set.mem_singleton_iff.mp
  rw [← (closedLineArtinBranch_geometry K S x).2.2]
  exact ⟨(i x) default,rfl⟩

variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "P" x:arg => Scheme.pointSmallEtale (closedLineArtinPoint K S x)

/-- For a finite geometric Artin scheme, an independent isomorphism of
modules at each closed point gives an isomorphism of étale module sheaves. -/
@[no_expose] def closedLineArtinPoint_glue (F G : Sheaf (B S).smallEtaleTopology M)
    (e : ∀ x : PrimeSpectrum S, (P x).sheafFiber.obj F ≅ (P x).sheafFiber.obj G) : F ≅ G := by
  let : IsArtinianRing S := .of_finite K S
  let p := closedLineArtinPoint K S
  letI : ∀ x, IsClosedImmersion (p x) := closedLineArtinPoint_closed K S
  have inj : Function.Injective fun x ↦ p x default := by
    intro x y h
    simpa only [p,closedLineArtinPoint_image] using h
  have germs (H : Sheaf (B S).smallEtaleTopology M) : IsIso (punctureGerms (A := M) p H) :=
    punctureGerms_isIso (A := M) p H inj (fun x h ↦ (h x (closedLineArtinPoint_image K S x).symm).elim)
  letI := germs F
  letI := germs G
  exact asIso (punctureGerms (A := M) p F) ≪≫ Pi.mapIso (fun x ↦ (P x).skyscraperSheafFunctor.mapIso (e x)) ≪≫
    (asIso (punctureGerms (A := M) p G)).symm

end DimensionGrowth.EndpointOrthogonality
