/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedStalkSpectrum
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalSelectorPoint

/-! Closed-point spectra on the descended principal chart. The signed graph
and its compactification are chosen once over the chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections EtaleLinearHom
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] [Algebra K (Alg k)]
    {m n b : ℕ} (A : Phase k m n) (I : Ideal (Poly K m)) (g : Poly K m)
    (T : OpenClosedCut (Spec (.of (Poly K (m+(n+2))))))
local notation "Ω" => Alg k
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "T₀" => T.pull (sp (principalGraphCoordinateMap I g (n+2)))
local notation "scalars" => ((algebraMap K (R)).comp (algebraMap k K)).toAlgebra
variable [Nontrivial (markedChartRing (Localization.Away (Ideal.Quotient.mk I g)) ((1 : Fin 2).natAdd n))]
    (et : Algebra.Etale (markedChartRing (Localization.Away (Ideal.Quotient.mk I g)) ((1 : Fin 2).natAdd n))
      (Cover (algebraMap (Poly (Localization.Away (Ideal.Quotient.mk I g)) (n+2))
        (markedChartRing (Localization.Away (Ideal.Quotient.mk I g)) ((1 : Fin 2).natAdd n)) (X ((1 : Fin 2).natAdd n)))))
    (J : CompactificationOf (Over.mk (markedChartStructure (Localization.Away (Ideal.Quotient.mk I g)) ((1 : Fin 2).natAdd n))))
    (fibres : ∀ z ∈ principalParameterLocus (k:=k) I g,
      T.pull (Spec.map (CommRingCat.ofHom (jointParameterEvaluation (K:=K) (n+2) z))) =
        canonicalSupportCut (Alg k) (graph (A.domain z) (A.value z) (A.unit z)) ((n+2)+1))
    (raw : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))

variable {E : Type} [Field E] [Fintype E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    [Algebra E (Alg k)] [IsScalarTower k E (Alg k)] [IsScalarTower K E (Alg k)] [IsGalois E (Alg k)]
    (a : Localization.Away (Ideal.Quotient.mk I g) →ₐ[K] E)
local notation "u" => (principalPolynomialPointsEquiv (F:=K) (L:=E) (n:=m) I g a).val
local notation "t" => extendVec (n:=m) (algebraMap E Ω) (u)

include fibres in
/-- For every finite field of parameters, evaluating the relative direct
image on the principal chart gives the highest-weight multiset of the
original phase in the last surviving degree, with multiplicities. -/
theorem principalGraph_topRoots_atParameter (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q)
    {i : ℕ} (hi : i ≤ 2*n) (cut : ∀ j > i, (((σ).withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ (t) j = 0) :
    ((σ).eigenvalues A ψ (IsScalarTower.toAlgHom k E Ω) (u) i).filter
      (fun z ↦ ‖z‖ = (residueSize E)^((i:ℝ)/2)) =
      (@relativeMarkedStalkRoots k (R) E _ _ _ (scalars) _ _ n _ (T₀) et J a.toRingHom ι ψ p q _ _ card i).filter
        (fun z ↦ ‖z‖ = (residueSize E)^((i:ℝ)/2)) := by
  let : Algebra k (R) := scalars
  have base (c : k) : a (algebraMap k (R) c) = algebraMap k E c :=
    (a.commutes (algebraMap k K c)).trans (IsScalarTower.algebraMap_apply k K E c).symm
  have hp : 2 ≠ p := fun e ↦ odd ((Algebra.ringChar_eq k E).trans ((ringChar.eq E p).trans e.symm))
  exact arithmeticSeed_topRoots_relativeStalk (T₀) et J a.toRingHom ι ψ p q card A (u) base
    (principalGraphSelector_atParameter A I g T desc fibres a) raw odd desc size nt hp hi cut

end DimensionGrowth.Deligne
