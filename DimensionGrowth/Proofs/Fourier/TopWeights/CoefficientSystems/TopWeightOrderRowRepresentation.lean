/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightActualPrincipalOrderRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightRealizabilityRestriction
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseCharacterPrincipalPiece

/-! Applying the character-field weight calculation to a representation
whose residue Frobenius spectra agree with the actual compact order row. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.SmallEtale MvPolynomial Matrix
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 700000

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K] [Algebra K (Alg k)] [IsScalarTower k K (Alg k)]
    {p n b : ℕ} (A : Phase k p n) (I : Ideal (Poly K p)) (g : Poly K p)
    (raw : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i d : ℕ)
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "S" => principalParameterLocus (k:=k) I g
local notation "X" => Spec (.of (R))
local notation "f" => Spec.algebraMap K (R)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "eχ" => ι.comp (characterCoefficientField ι ψ).subtype
local notation "seed" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((seed).withBettiGraphRanks ι).withGeometricRanks ι

variable [LocallyOfFiniteType (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))]
    [SmoothOfRelativeDimension d (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g)))]
    [ConnectedSpace (Spec (.of (Localization.Away (Ideal.Quotient.mk I g))))]
    [ConnectedSpace ↥(pullback (Spec.algebraMap K (Localization.Away (Ideal.Quotient.mk I g))) (Spec.algebraMap K (Alg K)))]
variable (a₀ : Localization.Away (Ideal.Quotient.mk I g) →ₐ[K] K)
variable (rows : ℕ → ℕᵒᵖ ⥤ EtaleModules.{0,0} ↥(characterOrder ι ψ)
    (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))))
variable (x : GeometricPoint (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))))
variable {l r : ℕ} (basis : Module.Basis (Fin l) ℚ_[2] ↥(characterCoefficientField ι ψ))
variable (ρ : EtaleFundamentalGroup (Spec (.of (Localization.Away (Ideal.Quotient.mk I g)))) x →*
    GL (Fin r) ↥(characterCoefficientField ι ψ))

/-- A companion on one nonempty open and the unfiltered roots of
the marked order tower give the End piece. At a surjective evaluation
over E the residue degree is [E:K], giving the weight filter on the stratum. -/
theorem principalOrderRowPiece_of_denseRealization (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (cmp : PrincipalOrderRowComparison A I g raw ι ψ i a₀ rows)
    (ct : Continuous (restrictScalarsRep basis ρ))
    (real : DenseOpenIotaRealizable (f) x (ι.comp (algebraMap ℚ_[2] Coeff)) (restrictScalarsRep basis ρ))
    (residue : ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
      (a : (R) →ₐ[K] E), Function.Surjective a → ∀ (ℓ m : ℕ) [Fact ℓ.Prime] [CharP E ℓ] (card : Fintype.card E = ℓ^m),
        characterOrderFrobeniusRoots ι ψ (Functor.whiskerLeft (rows i)
          (geometricFrobeniusStalkFunctor (ModuleCat.{1} (O)) (Alg E) ℓ m card (Spec.map (CommRingCat.ofHom a.toRingHom)))) =
          ((ρ (geometricFrobeniusFamily (f) x (affineEvaluationClosedPoint a))).val.charpoly.map (eχ)).roots) :
    TopWeightPiece (H) A ψ i d (S) := by
  apply arithmeticSeed_characterPrincipalPiece_of_denseRealization raw ι I g A ψ odd desc size nt i d x a₀ basis ρ ct real
  intro E _ _ _ _ _ j agree a onto
  let ℓ := ringChar E
  have : CharP E ℓ := ringChar.charP E
  have : Fact ℓ.Prime := ⟨CharP.char_is_prime E ℓ⟩
  obtain ⟨m,_,card⟩ := FiniteField.card E ℓ
  let y := affineEvaluationClosedPoint a
  have deg : residueDegree (f) y.val = Module.finrank K E := affinePoint_degree_of_surjective a onto (AlgHom.id K E)
  have radius : (residueSize E)^((i:ℝ)/2) = ((Fintype.card K : ℝ)^((i:ℝ)/2))^residueDegree (f) y.val := by
    rw [deg,residueSize,Module.card_eq_pow_finrank (K:=K) (V:=E),Nat.cast_pow,
      ←Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity)]
  rw [cmp.roots j agree a ℓ m card,residue E a onto ℓ m card,radius]

/-- A global companion and the unfiltered roots of the actual row give
the principal End piece. -/
theorem principalOrderRowPiece_of_representation (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (cmp : PrincipalOrderRowComparison A I g raw ι ψ i a₀ rows)
    (ct : Continuous (restrictScalarsRep basis ρ))
    (real : IsIotaRealizable (f) x (ι.comp (algebraMap ℚ_[2] Coeff)) (restrictScalarsRep basis ρ))
    (residue : ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
      (a : (R) →ₐ[K] E), Function.Surjective a → ∀ (ℓ m : ℕ) [Fact ℓ.Prime] [CharP E ℓ] (card : Fintype.card E = ℓ^m),
        characterOrderFrobeniusRoots ι ψ (Functor.whiskerLeft (rows i)
          (geometricFrobeniusStalkFunctor (ModuleCat.{1} (O)) (Alg E) ℓ m card (Spec.map (CommRingCat.ofHom a.toRingHom)))) =
          ((ρ (geometricFrobeniusFamily (f) x (affineEvaluationClosedPoint a))).val.charpoly.map (eχ)).roots) :
    TopWeightPiece (H) A ψ i d (S) := by
  exact principalOrderRowPiece_of_denseRealization A I g raw ι ψ i d a₀ rows x basis ρ odd desc size nt cmp ct
    (denseOpenIotaRealizable_of_global (f) x _ _ real) residue

end DimensionGrowth.Deligne
