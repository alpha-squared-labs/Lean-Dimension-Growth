/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticOrderRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalOrderSpectrum

/-! The original compact direct-image rows over a single arithmetic chart,
with their levelwise lissity, finite rational marked stalk and Frobenius
multisets at every embedded finite-field parameter. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.Frobenius Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections EtaleLinearHom
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 750000

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K] [Algebra K (Alg k)]
    [IsScalarTower k K (Alg k)] {p n b : ℕ} (A : Phase k p n) (I : Ideal (Poly K p)) (g : Poly K p)
    (raw : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ)
local notation "Ω" => Alg k
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "S" => principalParameterLocus (k:=k) I g
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "seed" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((seed).withBettiGraphRanks ι).withGeometricRanks ι
local notation "sp" u:arg => Spec.map (CommRingCat.ofHom u)
local notation "coords" a:arg => (principalPolynomialPointsEquiv I g a).val
local notation "field" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (O)) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)

/-- The comparison applies to the very same sheaf diagrams at the mark and
at all finite-field points. In the latter comparison the embedding of the
point field into the fixed algebraic closure is explicit. -/
structure PrincipalOrderRowComparison (a₀ : (R) →ₐ[K] K)
    (rows : ℕ → ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) (Spec (.of (R)))) : Prop where
  lisse (j : ℕ) (m : ℕᵒᵖ) : IsFiniteTypeLocallyConstant (O) (Spec (.of (R))).smallEtaleTopology ((rows j).obj m)
  finiteMark : Module.Finite (Kχ) ((field).obj ((rows i) ⋙ rationalPointStalkFunctor.{0,0} (O) (Alg K) (sp a₀.toRingHom)))
  roots {E : Type} [Field E] [Fintype E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
      (j : E →ₐ[k] Ω) (agree : ∀ c : K, j (algebraMap K E c) = algebraMap K Ω c)
      (a : (R) →ₐ[K] E) (ℓ m : ℕ) [Fact ℓ.Prime] [CharP E ℓ] (card : Fintype.card E = ℓ^m) :
      ((seed).eigenvalues A ψ j (coords a) i).filter (fun z ↦ ‖z‖ = (residueSize E)^((i:ℝ)/2)) =
        (characterOrderFrobeniusRoots ι ψ (Functor.whiskerLeft (rows i)
          (geometricFrobeniusStalkFunctor (ModuleCat.{1} (O)) (Alg E) ℓ m card (sp a.toRingHom)))).filter
          (fun z ↦ ‖z‖ = (residueSize E)^((i:ℝ)/2))

variable {F : ℕ}
variable (Q : PrimeSpectrum (Poly (Alg k) p))
variable (model : I.map (MvPolynomial.map (algebraMap K (Alg k))) = Q.asIdeal)
variable (s : IntegralPatternFormat F) (θ : IntegralPatternRing (p+n+2) F s →+* Alg k)
variable (T : OpenClosedCut (Spec (.of (Poly K (p+(n+2))))))
variable (U : OpenClosedCut (Spec (.of (Poly (Poly (Alg k) p ⧸ Q.asIdeal) (n+2)))))
local notation "D" => MvPolynomial.map (algebraMap K Ω) g
local notation "v" => ((0 : Fin 2).natAdd n)
local notation "w" => ((1 : Fin 2).natAdd n)
local notation "cm" => markedChartRing (R) (w)
local notation "unit" => algebraMap (Poly (R) (n+2)) (cm) (X (w))
local notation "T₀" => T.pull (sp (principalGraphCoordinateMap I g (n+2)))
local notation "principalScalar" => ((algebraMap K (R)).comp (algebraMap k K)).toAlgebra

section Comparison

include model in
/-- All geometric and arithmetic comparisons use a single descended cut. -/
theorem actualPrincipalOrderRows_compare (matchTree : T.pull (sp (((MvPolynomial.map (σ:=Fin (n+2)) (Ideal.Quotient.mk Q.asIdeal)).comp
      (jointAsFibre Ω p (n+2))).comp (MvPolynomial.map (algebraMap K Ω)))) = U)
    (tree : ComponentGraphSelector A s θ Q (D) U) (masks : s.2 = Finset.univ)
    (data : ∀ a, originalParameterCellOrderData s a θ Q (D) ι ψ)
    (fibres : ∀ z ∈ S, T.pull (sp (jointParameterEvaluation (K:=K) (n+2) z)) =
      canonicalSupportCut Ω (graph (A.domain z) (A.value z) (A.unit z)) ((n+2)+1))
    [IsDomain (Localization.Away (Ideal.Quotient.mk Q.asIdeal (MvPolynomial.map (algebraMap K (Alg k)) g)))]
    [Nontrivial (markedChartRing (Localization.Away (Ideal.Quotient.mk I g)) ((1 : Fin 2).natAdd n))]
    (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (hi : i ≤ 2*n)
    (cut : ∀ t ∈ S, ∀ j > i, (H).rank A ψ t j = 0) (a₀ : (R) →ₐ[K] K)
    (positive : (H).weightRank A ψ (extendVec (algebraMap K Ω) (coords a₀)) i i ≠ 0)
    (et : Algebra.Etale (cm) (Cover (unit))) (J : CompactificationOf (Over.mk (markedChartStructure (R) (w)))) :
    PrincipalOrderRowComparison A I g raw ι ψ i a₀ (fun j ↦ @markedOrderCompactRows k (R) _ _ _ (principalScalar) _
      (v) (w) _ (T₀) ι ψ et J j) := by
  have on {E : Type} [Field E] [Algebra K E] (u : E →ₐ[K] Ω) (a : (R) →ₐ[K] E) :
      extendVec u.toRingHom (coords a) ∈ S := by
    rw [←principalParameter_coordinates_comp I g a u]
    exact (principalPolynomialPointsEquiv I g (u.comp a)).property
  have : IsAlgClosure K Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=k) K⟩
  constructor
  · exact markedOrderCompactRows_arithmeticLisse A I g Q model s θ T U matchTree tree masks ι ψ odd data et J
  · exact principalOrder_finite_of_positiveWeight A I g T et J fibres raw ι ψ a₀ odd desc size nt hi
      (cut _ (on (Algebra.ofId K Ω) a₀)) positive
  · intro E _ _ _ _ _ j agree a ℓ m _ _ card
    let : Algebra E Ω := j.toRingHom.toAlgebra
    have : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq fun c ↦ (j.commutes c).symm
    have : IsScalarTower K E Ω := IsScalarTower.of_algebraMap_eq fun c ↦ (agree c).symm
    have : IsAlgClosure E Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=k) E⟩
    exact principalOrder_topRoots_atParameter A I g T et J fibres raw ι ψ a odd desc size nt ℓ m card hi
      (cut _ (on (IsScalarTower.toAlgHom K E Ω) a))

end Comparison
end DimensionGrowth.Deligne
