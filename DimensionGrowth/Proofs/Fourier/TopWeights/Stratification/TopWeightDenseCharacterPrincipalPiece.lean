/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseRealizableBlocks
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterPrincipalPiece
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightRealizableCoefficientPiece

/-! The character-field weight filter from a companion over one nonempty open. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((σ).withBettiGraphRanks ι).withGeometricRanks ι
variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K]
    [Algebra K (Alg k)] [IsScalarTower k K (Alg k)] {p n b : ℕ} (I : Ideal (Poly K p)) (g : Poly K p)
    (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (i : ℕ)
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "X" => Spec (.of (R))
local notation "f" => Spec.algebraMap K (R)
local notation "S" => principalParameterLocus (k:=k) I g
local notation "coords" a:arg => (principalPolynomialPointsEquiv I g (a)).val
local notation "closedAt" fieldArg:arg a:arg => affineEvaluationClosedPoint (K:=K) (T:=(R)) (L:=(fieldArg)) (a)

variable [LocallyOfFiniteType (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))]

variable (d : ℕ) [SmoothOfRelativeDimension d (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))] [ConnectedSpace (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))]
    [ConnectedSpace ↥(Limits.pullback (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g))) (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K)))))]
    (x : GeometricPoint (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))))
    (a₀ : Localization.Away (Ideal.Quotient.mk I g) →ₐ[K] K)
local notation "mark" => affineEvaluationClosedPoint (K:=K) (T:=(R)) (L:=K) a₀
local notation "Fr" y:arg => geometricFrobeniusFamily (f) x (y)

local notation "Kχ" => BettiPhaseGraph.characterCoefficientField ι ψ
local notation "eχ" => ι.comp (BettiPhaseGraph.characterCoefficientField ι ψ).subtype

include odd desc size nt a₀ in
/-- One dense-open realization of the restriction of scalars suffices
to cut out the prescribed weight on the whole principal stratum. -/
theorem arithmeticSeed_characterPrincipalPiece_of_denseRealization
    {l r : ℕ} (bχ : Module.Basis (Fin l) ℚ_[2] (Kχ))
    (ρ : EtaleFundamentalGroup (X) x →* GL (Fin r) (Kχ)) (ct : Continuous (restrictScalarsRep bχ ρ))
    (real : DenseOpenIotaRealizable (f) x (ι.comp (algebraMap ℚ_[2] Coeff)) (restrictScalarsRep bχ ρ))
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        let y := closedAt L a
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          ((ρ (Fr y)).val.charpoly.map (eχ)).roots.filter (fun z ↦
            ‖z‖ = ((Fintype.card K : ℝ)^((i:ℝ)/2))^residueDegree (f) y.val)) :
    TopWeightPiece (H) A ψ i d (S) := by
  have : IsGalois ℚ_[2] (Kχ) := BettiPhaseGraph.characterCoefficientField_isGalois ι ψ
  have oddK : ringChar K ≠ 2 := fun h ↦ odd ((Algebra.ringChar_eq k K).trans h)
  apply arithmeticSeed_coefficientPrincipalPiece_of_blockRadii raw ι I g A ψ odd desc size nt i d x a₀ bχ ρ ct (eχ) _ residue
  intro L _ _ _ _ _ _ s b' J _ rank ξ blocks pol h agree t
  exact characterBlocks_globalRadii_of_denseRealization (f) d oddK x bχ ρ ct
    (ι.comp (algebraMap ℚ_[2] Coeff)) real b' rank ξ blocks pol h agree t

end DimensionGrowth.Deligne
