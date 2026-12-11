/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMixedMonodromyFactors
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalCurvePiece
import all DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalCurvePiece

/-! The original marked principal-piece implication for a mixed lisse
parameter system in every dimension, conditional on the connected-cover
curve construction. The weight factors and their normalization are derived
from that system. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix MvPolynomial
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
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
    (e : ℚ_[2] →+* ℂ)
local notation "mark" => affineEvaluationClosedPoint (K:=K) (T:=(R)) (L:=K) a₀
local notation "Fr" y:arg => geometricFrobeniusFamily (f) x (y)

include odd desc size nt a₀ in
/-- A mixed realizable monodromy representation whose residue-field roots
agree with the original phase gives the `Claim.detectTopWeight` piece in every dimension
where the connected-cover test curves through the rational mark exist. -/
theorem arithmeticSeed_mixedPrincipalPiece_of_testCurves (curves : ∀ Y : FiniteEtaleOver (X), ConnectedSpace Y.left → HasConnectedMonodromyTestCurves (f) mark Y) {r : ℕ}
    (ρ : EtaleFundamentalGroup (X) x →* GL (Fin r) ℚ_[2]) (ct : Continuous ρ) (w : ℤ)
    (mixed : IsPointwiseMixedOfWeightLE (f) x (Fintype.card K) e w ρ) (real : IsIotaRealizable (f) x e ρ)
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        let y := closedAt L a
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          (closedRepresentationRoots (f) x ρ e y).filter (fun z ↦
            ‖z‖ = ((Fintype.card K : ℝ)^((i:ℝ)/2))^residueDegree (f) y.val)) :
    TopWeightPiece (H) A ψ i d (S) := by
  classical
  have hp : 2 ≠ ringChar K := fun h ↦ odd ((Algebra.ringChar_eq k K).trans h.symm)
  obtain ⟨E,l,b,J,rank,τ,good,pol,pure⟩ := mixedRepresentation_pureBlocks_of_testCurves (f) x hp ρ ct e w mixed real mark
    (principalParameter_rationalPoint_degree I g a₀) curves
  let : Algebra ℚ_[2] ℂ := e.toAlgebra
  have : FiniteDimensional ℚ_[2] E := Module.Finite.of_basis b
  let θ : E →ₐ[ℚ_[2]] ℂ := IsAlgClosed.lift
  have comp : θ.toRingHom.comp (algebraMap ℚ_[2] E) = e := RingHom.ext θ.commutes
  apply arithmeticSeed_gradedPrincipalPiece raw ι I g A ψ odd desc size nt i d x a₀ E b rank τ
    (fun t ↦ (good t).2) (fun t ↦ (good t).1) θ.toRingHom (fun y ↦ (ρ (Fr y)).val.charpoly.map (algebraMap ℚ_[2] E))
    (fun y ↦ pol (Fr y))
  · intro t η hη
    obtain ⟨u,_,hu⟩ := pure t η (fun a ↦ (hη a).trans (θ.commutes a))
    exact ⟨u,hu⟩
  · intro L _ _ _ _ _ j hj a onto
    simpa only [Polynomial.map_map,comp,closedRepresentationRoots] using residue L j hj a onto

variable [AlgebraicGeometry.IsNoetherian (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))]

include odd desc size nt a₀ x in
/-- The same implication for the full Frobenius stalks of a mixed
realizable arithmetic lisse sheaf. Only residue fields are compared. -/
theorem arithmeticSeed_lissePrincipalPiece_of_testCurves (curves : ∀ Y : FiniteEtaleOver (X), ConnectedSpace Y.left → HasConnectedMonodromyTestCurves (f) mark Y) (w : ℤ)
    (Z : closedPoints (X) → Multiset ℂ) (spec : IsMixedLisseStalkSpectrum (f) e w Z)
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        let y := closedAt L a
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((i:ℝ)/2)) =
          (Z y).filter (fun z ↦ ‖z‖ = ((Fintype.card K : ℝ)^((i:ℝ)/2))^residueDegree (f) y.val)) :
    TopWeightPiece (H) A ψ i d (S) := by
  obtain ⟨r,ρ,ct,mixed,real,pol⟩ := mixedRepresentation_of_lisseSpectrum (f) x e w Z spec
  apply arithmeticSeed_mixedPrincipalPiece_of_testCurves raw ι I g A ψ odd desc size nt i d x a₀ e curves ρ ct w mixed real
  intro L _ _ _ _ _ j hj a onto
  simpa only [pol] using residue L j hj a onto

end DimensionGrowth.Deligne
