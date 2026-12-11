/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightOrderMarkedStalk
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalStalkSpectrum
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialFibreRealization

/-! The actual character-order representation space at a positive marked point
and the weight multiplicities at finite-field evaluations of the same family. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections EtaleLinearHom
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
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

local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "rows" i:arg => @markedOrderCompactRows k (R) _ _ _ (scalars) _ ((0 : Fin 2).natAdd n)
  ((1 : Fin 2).natAdd n) _ (T₀) ι ψ et J (i:ℤ)
local notation "Fr" p:arg q:arg card:arg => geometricFrobeniusStalkFunctor (ModuleCat.{1} (O)) (Alg E) p q card (sp a.toRingHom)
local notation "st" => rationalPointStalkFunctor.{0,0} (O) (Alg E) (sp a.toRingHom)
local notation "field" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (O)) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)
local notation "H" => ((σ).withBettiGraphRanks ι).withGeometricRanks ι

include fibres in
/-- The original degree-i weight-i multiset comes from the Frobenius of
the arithmetic row on the character's own finite coefficient field. -/
theorem principalOrder_topRoots_atParameter (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q)
    {i : ℕ} (hi : i ≤ 2*n) (cut : ∀ j > i, (H).rank A ψ (t) j = 0) :
    ((σ).eigenvalues A ψ (IsScalarTower.toAlgHom k E Ω) (u) i).filter
      (fun z ↦ ‖z‖ = (residueSize E)^((i:ℝ)/2)) =
      (characterOrderFrobeniusRoots ι ψ (Functor.whiskerLeft (rows i) (Fr p q card))).filter
        (fun z ↦ ‖z‖ = (residueSize E)^((i:ℝ)/2)) := by
  let : Algebra k (R) := scalars
  have base (c : k) : a (algebraMap k (R) c) = algebraMap k E c :=
    (a.commutes (algebraMap k K c)).trans (IsScalarTower.algebraMap_apply k K E c).symm
  rw [markedOrderCompactRows_frobeniusRoots ι ψ (T₀) et J a.toRingHom base odd p q card i]
  exact principalGraph_topRoots_atParameter A I g T et J fibres raw ι ψ a odd desc size nt p q card hi cut

include fibres in
/-- A positive original weight at the mark gives a genuinely
finite-dimensional rational stalk in the original character field. -/
theorem principalOrder_finite_of_positiveWeight (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) {i : ℕ} (hi : i ≤ 2*n)
    (cut : ∀ j > i, (H).rank A ψ (t) j = 0) (positive : (H).weightRank A ψ (t) i i ≠ 0) :
    Module.Finite (Kχ) ((field).obj ((rows i) ⋙ (st))) := by
  classical
  let p := ringChar E
  have : CharP E p := ringChar.charP E
  have : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  obtain ⟨q,_,card⟩ := FiniteField.card E p
  have eq := principalOrder_topRoots_atParameter A I g T et J fibres raw ι ψ a odd desc size nt p q card hi cut
  have trace := traceAndWeights_of_nonprincipalSpectra raw ι
    (nonprincipalSpectra_of_polynomialFibres raw ι (polynomialFibreSpectra raw ι))
  have count := ((trace k m n A ψ odd desc ⟨b,size⟩ nt E (IsScalarTower.toAlgHom k E Ω) (u)).1 i).2.2.1 (i:ℤ)
  by_contra infinite
  rw [characterOrderFrobeniusRoots,dite_eq_right infinite,Multiset.filter_zero] at eq
  apply positive
  apply count.trans
  change (((σ).eigenvalues A ψ (IsScalarTower.toAlgHom k E Ω) (u) i).filter
    (fun z ↦ ‖z‖ = (residueSize E)^(((i:ℤ):ℝ)/2))).card = 0
  simpa only [Int.cast_natCast,Multiset.card_zero] using congrArg Multiset.card eq

end DimensionGrowth.Deligne
