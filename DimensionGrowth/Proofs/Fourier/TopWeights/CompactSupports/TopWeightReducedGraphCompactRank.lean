/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticGraphSpectrum
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericFibreSignedTower
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedPhaseGraphRank
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueStacksCompactRanks
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRanks

/-! Degreewise ranks of the arithmetic signed compact cohomology of a
constructible set presented by its reduced closure and two coordinates. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph EtaleCompactSections EllipticArtinSchreier
  ArtinSchreierTwist.FiniteCoefficients EllipticHalving FourierConstructibleCurve
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    [Algebra E (Alg k)] [IsScalarTower k E (Alg k)] {m : ℕ} (S : Set (Vec (Alg k) m))
    (cx : ∃ b, complexity S b) (non : S.Nonempty) (a w : Fin m) (nz : ∀ y ∈ S, eval y (X w) ≠ 0)
    (I : Ideal (Poly E m)) (odd : ringChar k ≠ 2)
    (J : CompactificationOf (Over.mk (Spec.algebraMap E (Localization.Away (Ideal.Quotient.mk I (X w))))))
    [Nontrivial (Localization.Away (Ideal.Quotient.mk I (X w)))]
local notation "Ω" => Alg k
local notation "mapE" => MvPolynomial.map (σ:=Fin m) (algebraMap E Ω)
local notation "N" => vanishingIdeal Ω S
local notation "R₀" => Localization.Away (Ideal.Quotient.mk I (X w))
local notation "R₁" => Localization.Away (Ideal.Quotient.mk (N) (X w))
local notation "cls" j:arg => principalPolynomialClass I (X w) (X j)
local notation "f" => Spec.algebraMap E (R₀)
local notation "chart" => Spec.map (CommRingCat.ofHom (localizedPolynomialMap I (X w)))
local notation "Λ" => Integral k
local notation "T" => canonicalSupportCut E S (m+1)
local notation "D" => polynomialChartSignedTower (k:=k) (X a) (X w) odd I ⋙ ((T).pull (chart)).selector (Λ)
local notation "up" => sheafCompose (Spec (.of (R₀))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))

include cx non nz in
/-- On a reduced model over E, taking compact cohomology on the original
geometric closure recovers the geometric weighted polynomial module. -/
theorem reducedChart_compactRank (reduced : I.map (mapE) = (N))
    (stable : ∀ (σ : Ω ≃ₐ[E] Ω) y, extendVec σ.toRingHom y ∈ S ↔ y ∈ S)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) (seed : EtaleData) :
    Module.finrank Coeff ((stacksCharacterLimit ι ψ).obj (((D) ⋙ (up)) ⋙
      compactSupportSheafCohomology (Λ) (f) J Ω (i:ℤ))) =
      Module.finrank Coeff (geometricWeightedPolynomialCompactModule S (X a) (X w) cx nz odd ι ψ i) := by
  let P := polynomialConstructibleModel (k:=k) S (X a) cx non
  let Q := polynomialConstructibleModel (k:=k) S (X w) cx non
  let original := geometricPolynomialPhaseWithUnit (k:=k) S (X a) (fun y ↦ eval y (X w))
  let e := polynomialClosureScalarEquiv I (N) reduced
  have co (v : Poly E m) : baseChartRingMap e (Ideal.Quotient.mk I v) = Ideal.Quotient.mk (N) ((mapE) v) :=
    polynomialReduced_closureClass I (N) reduced v
  have eq : baseChartRingMap e (Ideal.Quotient.mk I (X w)) = Q.phase := by
    rw [co,map_X]; rfl
  let u := principalChartScalarExtension e (Ideal.Quotient.mk I (X w)) Q.phase eq
  let h := baseChartRingMap u
  let C := compactificationOfScalarEquiv u J
  let loc := algebraMap (fourierComponentRing S) Q.unitChart
  have value (v : Poly E m) : h (principalPolynomialClass I (X w) v) = loc (Ideal.Quotient.mk (N) ((mapE) v)) :=
    (principalChartScalarExtension_class e _ _ eq _).trans (congrArg loc (co v))
  have comm (c : k) : h (algebraMap E (R₀) (algebraMap k E c)) = algebraMap Ω Q.unitChart (algebraMap k Ω c) :=
    (baseChartRingMap_algebraMap u _).trans (congrArg (algebraMap Ω Q.unitChart) (IsScalarTower.algebraMap_apply k E Ω c).symm)
  let : Algebra k (R₀) := ((algebraMap E (R₀)).comp (algebraMap k E)).toAlgebra
  have : IsNoetherian (Spec (.of Q.unitChart)) := finiteTypeSpecNoetherian Ω Q.unitChart
  have : IsAlgClosure E Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=k) E⟩
  have square : Spec.map (CommRingCat.ofHom h) ≫ (chart) =
      supportChartMap S (Spec.algebraMap (fourierComponentRing S) Q.unitChart) ≫ Spec.map (CommRingCat.ofHom (mapE)) := by
    simp only [supportChartMap,Spec.algebraMap,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext value))
  have phase : h (cls a) = loc P.phase := by rw [value,map_X]; rfl
  have unit : h (cls w) = loc Q.phase := by rw [value,map_X]; rfl
  have fin := stacksDescendedCompactTower_finrank (f) J h C.j (compactOpenOfScalarEquiv_square u J) (D) i ι ψ
  refine fin.trans (Eq.trans ?_ (geometricRanks_weightedPolynomial S (X a) (X w) cx nz odd ι ψ i seed))
  exact genericFibreSignedCompactRank original 0 P Q (cls a) (cls w) _ (φ:=algebraMap E Ω)
    (T) (chart) h (canonicalSupportCut_baseChange S stable (m+1)) square comm phase unit odd nz
    cx.choose_spec C seed ι ψ i

end DimensionGrowth.Deligne
