/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockComparison
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockVector
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalWittKernel

/-! The compact and ordinary normalized vector Fourier transforms in every dimension. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph Katz
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (unit : IsUnit (Fintype.card k : Λ)) (sum : ∑ t : k, ψ t = 0) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "f" => fourierVectorBase k m
local notation "p₂" => pullback.snd (f) (f)
local notation "z" => blockVector_planeIso k m
local notation "b" => blockProjection k m
local notation "G" K:arg => fourierVectorIntegrand k m Λ ψ B o K
variable (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "cmp" => normalizedVectorCompactToStar k m Λ ψ B o j
local notation "D" => DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))

include unit sum in
/-- The actual vector Fourier integrand has identical compact and ordinary
direct images over the full frequency space for every compactification and every D⁺ input. -/
theorem vectorSpace_compactToStar (cpt : CompactificationOf (Over.mk (p₂))) (K : D) :
    IsIso ((derivedLowerShriekToDirectImage.{0,0} Λ (p₂) cpt).app (G K)) := by
  have sq : IsPullback (z).hom (b) (p₂) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa only [Category.comp_id, blockProjection] using blockVector_frequency k m⟩
  apply compactToStar_of_coordinateIso Λ (Iso.refl _) (z).hom sq
  exact (NatTrans.isIso_app_iff_of_iso _ (blockVector_integrandIso k m Λ ψ B o K)).2
    (blockCompactToStar Λ k ψ B o unit sum m k (cpt.baseChange sq) K)

include unit sum in
/-- The canonical normalized Fourier comparison is an isomorphism of functors
on all bounded-below complexes over the vector space. -/
theorem vectorSpace_normalizedComparison : IsIso (cmp) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro K
  let cpt := j.baseChange (IsPullback.of_hasPullback (f) (f))
  have := vectorSpace_compactToStar k m Λ ψ unit sum B o cpt K
  change IsIso ((shiftFunctor _ (m:ℤ)).map ((derivedLowerShriekToDirectImage.{0,0} Λ (p₂) cpt).app (G K)))
  infer_instance

include unit sum in
/-- The compact normalized transform on the vector space preserves every
signed upper support bound for a cohomologically bounded input. -/
theorem vectorSpace_upperSupport (K : D) (l₀ b₀ : ℤ) (h : ℕ) (lo : K.IsGE l₀) (hi : K.IsLE (l₀+h))
    (upper : etaleUpperSupport k Λ (f) K b₀) :
    etaleUpperSupport k Λ (f) ((normalizedVectorTransform k m Λ ψ B o j).obj K) b₀ := by
  have := vectorSpace_normalizedComparison k m Λ ψ unit sum B o j
  apply (normalizedVector_upperSupport_iff_mono k m Λ ψ B o j K l₀ b₀ h lo hi upper).2
  intros
  infer_instance

/-- The canonical comparison on the vector space at each positive precision of
the original character order over an odd finite field. -/
theorem vectorSpace_originalComparison (ι : Coeff →+* ℂ) (χ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : χ ≠ 1) (r : ℕ) :
    IsIso (normalizedVectorCompactToStar k m (characterOrderLevel ι χ (r+1))
      (originalOrderCharacter ι χ r) B (fourierOriginLift k) j) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let c := finiteCharacterResidue ι χ
  exact vectorSpace_normalizedComparison k m _ _ (originalOrder_cardUnit c odd r)
    (originalOrderCharacter_sum c odd nt r) B (fourierOriginLift k) j

end DimensionGrowth.Fourier
