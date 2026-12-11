/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightGeometricLisseDescent

/-! Finite type local constancy of the compact direct images at every
positive precision over the finite field defining the parameter chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph BettiIncidenceBaseChange EllipticArtinSchreier EllipticHalving KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K] [Algebra k K] [Algebra K (Alg k)] [IsScalarTower k K (Alg k)]
    {p n F : ℕ} (A : Phase k p n) (I : Ideal (Poly K p)) (g : Poly K p) (Q : PrimeSpectrum (Poly (Alg k) p))
    (model : I.map (MvPolynomial.map (algebraMap K (Alg k))) = Q.asIdeal)
    (s : IntegralPatternFormat F) (θ : IntegralPatternRing (p+n+2) F s →+* Alg k)
    (T : OpenClosedCut (Spec (.of (Poly K (p+(n+2))))))
    (U : OpenClosedCut (Spec (.of (Poly (Poly (Alg k) p ⧸ Q.asIdeal) (n+2)))))
local notation "Ω" => Alg k
local notation "D₀" => MvPolynomial.map (algebraMap K Ω) g
local notation "v₀" => ((0 : Fin 2).natAdd n)
local notation "w₀" => ((1 : Fin 2).natAdd n)
local notation "R₀" => Localization.Away (Ideal.Quotient.mk I g)
local notation "R₁" => Localization.Away (Ideal.Quotient.mk Q.asIdeal (D₀))
local notation "f₀" => markedChartStructure (R₀) (w₀)
local notation "sp" u:arg => Spec.map (CommRingCat.ofHom u)
local notation "β" => baseChartRingMap (R:=K) (S:=Ω) (A:=R₀) (A':=R₁) (polynomialPrincipalChartEquiv I Q.asIdeal model g)
local notation "T₀" => T.pull (sp (principalGraphCoordinateMap I g (n+2)))
local notation "cm" S:arg => markedChartRing S (w₀)
local notation "unit" S:arg => algebraMap (Poly S (n+2)) (cm S) (X (w₀))
local notation "principalScalar" => ((algebraMap K (R₀)).comp (algebraMap k K)).toAlgebra

variable (matchTree : T.pull (Spec.map (CommRingCat.ofHom (((MvPolynomial.map (σ:=Fin (n+2))
      (Ideal.Quotient.mk Q.asIdeal)).comp (jointAsFibre (Alg k) p (n+2))).comp (MvPolynomial.map (algebraMap K (Alg k)))))) = U)
    (tree : ComponentGraphSelector A s θ Q (MvPolynomial.map (algebraMap K (Alg k)) g) U)
    (masks : s.2 = Finset.univ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (data : ∀ a, originalParameterCellOrderData s a θ Q (MvPolynomial.map (algebraMap K (Alg k)) g) ι ψ)
    [IsDomain (Localization.Away (Ideal.Quotient.mk Q.asIdeal (MvPolynomial.map (algebraMap K (Alg k)) g)))]
    [Nontrivial (markedChartRing (Localization.Away (Ideal.Quotient.mk I g)) ((1 : Fin 2).natAdd n))]

include model matchTree tree masks odd data in
/-- The relative compact rows of the marked arithmetic graph are locally
constant and finitely generated at every precision on the original chart.
A single field of definition and compactification suffice for all degrees. -/
theorem markedOrderCompactRows_arithmeticLisse
    (et : Algebra.Etale (cm (R₀)) (Cover (unit (R₀))))
    (J : CompactificationOf (Over.mk (f₀))) (i : ℕ) (d : ℕᵒᵖ) :
    IsFiniteTypeLocallyConstant (characterOrder ι ψ) (Spec (.of (R₀))).smallEtaleTopology
      ((@markedOrderCompactRows k (R₀) _ _ _ (principalScalar) _ (v₀) (w₀) _ (T₀) ι ψ et J i).obj d) := by
  have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.tower_top (K:=k) K
  have : IsNoetherianRing (R₀) := inferInstanceAs (IsNoetherianRing (Localization.Away _))
  have : IsNoetherian (Spec (.of (R₀))) := isNoetherian_Spec.mpr inferInstance
  have : IsNoetherianRing (characterOrder ι ψ) := IsNoetherianRing.of_finite ℤ_[2] _
  let sq := AffineEtaleStalk.etaleChartBasePullback (polynomialPrincipalChartEquiv I Q.asIdeal model g)
  exact separableParameter_lisseDescent sq (characterOrder ι ψ) _
    (markedOrderCompactRows_geometricLisse A I g Q model s θ T U matchTree tree masks ι ψ odd data et J i d)

end DimensionGrowth.Deligne
