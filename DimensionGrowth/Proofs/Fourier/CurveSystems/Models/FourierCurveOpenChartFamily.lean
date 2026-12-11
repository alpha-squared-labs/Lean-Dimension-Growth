/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveFibreOpens

/-! The disjoint principal branch charts as open immersions into the given
constructible domain, with a finite complement inside that domain. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.CurveInterpolation

variable {B : Type} [CommRing B] {J : Type} (s : J → B) (W : (Spec (.of B)).Opens)
local notation "u" t:arg => Spec.algebraMap B (Localization.Away (s t))

/-- Lift the principal charts through the prescribed open; disjointness and
the cofinite covering are preserved on this open itself. -/
theorem principalBranches_in_open
    (inside : ∀ t, (PrimeSpectrum.basicOpen (s t) : Set (PrimeSpectrum B)) ⊆ (W : Set (Spec (.of B))))
    (disj : Pairwise fun t q ↦ Disjoint
      (PrimeSpectrum.basicOpen (s t) : Set (PrimeSpectrum B)) (PrimeSpectrum.basicOpen (s q)))
    (cofinite : (⋃ t, (PrimeSpectrum.basicOpen (s t) : Set (PrimeSpectrum B)))ᶜ.Finite) :
    ∃ v : ∀ t, Spec (.of (Localization.Away (s t))) ⟶ W.toScheme,
      (∀ t, IsOpenImmersion (v t)) ∧ (∀ t, v t ≫ W.ι = u t) ∧
      (Pairwise fun t q ↦ Disjoint (Set.range (v t)) (Set.range (v q))) ∧
      (⋃ t, Set.range (v t))ᶜ.Finite := by
  have range (t) : Set.range (u t) = (PrimeSpectrum.basicOpen (s t) : Set (PrimeSpectrum B)) :=
    PrimeSpectrum.localization_away_comap_range _ _
  let v (t) := IsOpenImmersion.lift W.ι (u t) (by rw [Scheme.Opens.range_ι,range]; exact inside t)
  have fac (t) : v t ≫ W.ι = u t := IsOpenImmersion.lift_fac ..
  have image (t) (x : W.toScheme) : x ∈ Set.range (v t) ↔ W.ι x ∈ (PrimeSpectrum.basicOpen (s t) : Set (PrimeSpectrum B)) := by
    rw [← range]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a,congrArg (fun f : Spec (.of (Localization.Away (s t))) ⟶ Spec (.of B) ↦ f a) (fac t).symm⟩
    · rintro ⟨a,eq⟩
      refine ⟨a,W.ι.isOpenEmbedding.injective ?_⟩
      exact (congrArg (fun f : Spec (.of (Localization.Away (s t))) ⟶ Spec (.of B) ↦ f a) (fac t)).trans eq
  refine ⟨v,fun t ↦ ?_,fac,?_,?_⟩
  · have : IsOpenImmersion (v t ≫ W.ι) := fac t ▸ inferInstanceAs (IsOpenImmersion (u t))
    exact IsOpenImmersion.of_comp (v t) W.ι
  · intro t q ne
    exact Set.disjoint_left.mpr fun x ht hq ↦ (Set.disjoint_left.mp (disj ne)) ((image t x).mp ht) ((image q x).mp hq)
  · apply (cofinite.preimage W.ι.isOpenEmbedding.injective.injOn).subset
    intro x hx h
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp h
    exact hx (Set.mem_iUnion.mpr ⟨t,(image t x).mpr ht⟩)

end DimensionGrowth.CurveInterpolation
