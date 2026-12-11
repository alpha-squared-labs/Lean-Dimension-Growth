/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierAdicUniversalStrata
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAllPrecisionStrata
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseRelativeKunneth

/-! Quantitative specialization of the actual signed dyadic tower on a
fixed finite-field incidence, including all its reduced base changes. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A R : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [CommRing R] [IsNoetherianRing R] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
    (g : Spec (.of A) ⟶ Spec (.of R)) [IsSeparated g] [LocallyOfFinitePresentation g] [QuasiCompact g]
    (J : CompactificationOf (Over.mk g))
local notation "Λ" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "q" n:arg => (orderLevelMap ι ψ ((n:ℕ)+1)).comp (modPow k (n+1))
local notation "G" n:arg => finiteEtaleSignedCoefficient (q n) u et r (originalOrderCharacter ι ψ n)

/-- For bounded polynomial substitutions in the fixed parameter ring, a
single principal cut on each component works at all signed precisions in
all degrees, after arbitrary reduced pullback. -/
theorem signedOrder_uniformComponentPullback (unit : IsUnit u) (odd : ringChar k ≠ 2) (w : R → ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (φ : R →+* Poly K p), (∀ a,(φ a).totalDegree ≤ w a) →
      ∀ P : PrimeSpectrum (Poly K p), ∃ d : Poly K p, d ∉ P.asIdeal ∧ d.totalDegree ≤ N ∧
        ∀ (V : Scheme.{0}) [IsReduced V] (c : V ⟶ Spec (.of (Poly K p))),
          (∀ z, P.asIdeal ≤ (c z).asIdeal ∧ d ∉ (c z).asIdeal) →
          ∀ (Z : Scheme.{0}) (t : Z ⟶ Spec (.of A)) (f : Z ⟶ V)
            (sq : IsPullback t f g (c ≫ Spec.map (CommRingCat.ofHom φ))) (n : ℕ) (i : ℤ),
            IsFiniteTypeLocallyConstant (Λ n) V.smallEtaleTopology
              (PhasePair.relativeCompactCohomology (Λ n) f (J.baseChange sq)
                ((etaleModuleInverseImage.{0,0} (Λ n) t).obj (G n)) i) := by
  classical
  let B := BigEtaleSite.ofSet ({Spec (.of A),Spec (.of R)} : Set Scheme.{0})
  have src : B.Contains (Spec (.of A)) := BigEtaleSite.contains_ofSet _ (by simp)
  have tgt : B.Contains (Spec (.of R)) := BigEtaleSite.contains_ofSet _ (by simp)
  obtain ⟨s,loc⟩ := signedOrder_allPrecisionsStratification ι ψ u et r B (B.obj _ tgt) g J src unit odd
  obtain ⟨N,cut⟩ := stratification_boundedComponent B tgt s w
  refine ⟨N,fun K _ p φ cap P ↦ ?_⟩
  obtain ⟨a,d,live,deg,hit⟩ := cut K p φ cap P
  refine ⟨d,live,deg,fun V _ c inside Z t f sq n i ↦ ?_⟩
  let v := B.inclusion.map (s.inclusion a)
  have := s.isImmersion a
  obtain ⟨l,fac⟩ := reduced_factorsThroughImmersion v (c ≫ Spec.map (CommRingCat.ofHom φ)) (by
    rintro _ ⟨y,rfl⟩
    exact hit (c y) (inside y).1 (inside y).2)
  apply isFiniteTypeLocallyConstant_congr _ _ (PhasePair.relativeCompactBaseChangeIso (Λ n) J sq (G n) i).symm
  rw [← fac]
  exact isFiniteTypeLocallyConstant_congr _ _ (etaleModuleInverseImageCompObjIso (Λ n) l v _).symm
    (Katz.finiteTypeLisse_inverseImage l _ _ (loc a n i))

end DimensionGrowth.Fourier
