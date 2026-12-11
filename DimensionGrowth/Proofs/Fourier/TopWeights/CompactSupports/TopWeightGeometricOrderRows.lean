/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalGraphBaseChange
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedRelativeRows
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedGraphCompactRows

/-! Geometric local constancy of the arithmetic relative compact rows
on the selected principal open. The entire descended tree and the
geometric mask certificate refer to the same component and parameter ring. -/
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

section Row
variable {k S : Type} [Field k] [Fintype k] [CommRing S] [Algebra k S] {m : ℕ}
    (v w : Fin m) [Nontrivial (markedChartRing S w)] (T : OpenClosedCut (Spec (.of (Poly S m))))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (et : Algebra.Etale (markedChartRing S w) (Cover (algebraMap (Poly S m) (markedChartRing S w) (X w))))
    (J : CompactificationOf (Over.mk (markedChartStructure S w))) (i : ℤ)

/-- The full diagram of relative compact rows at the original character
order on a principal marked chart. -/
@[expose] def markedOrderCompactRows : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) (Spec (.of S)) :=
  letI := ((algebraMap S (markedChartRing S w)).comp (algebraMap k S)).toAlgebra
  let c (j : Fin m) := algebraMap (Poly S m) (markedChartRing S w) (X j)
  selectedOrderDiagram (c v) (c w) (T.pull (markedChartOpen S w)) ι ψ et ⋙
    lowerShriekHomology (characterOrder ι ψ) (markedChartStructure S w) J i
end Row

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] [Algebra K (Alg k)] [IsScalarTower k K (Alg k)]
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
local notation "η" => algebraMap (Poly Ω p ⧸ Q.asIdeal) (R₁)
local notation "T₀" => T.pull (sp (principalGraphCoordinateMap I g (n+2)))
local notation "T₁" => U.pull (componentSelectorFibreMap (n+2) (η))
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
local instance geomMarkedDomain : IsDomain (cm (R₁)) := Localization.Away.isDomain (X_ne_zero (w₀))

include matchTree tree masks odd data in
/-- Every arithmetic compact row becomes finite type locally constant
on the full geometric principal chart, for any initial compactification. -/
theorem markedOrderCompactRows_geometricLisse
    (et : Algebra.Etale (cm (R₀)) (Cover (unit (R₀))))
    (J : CompactificationOf (Over.mk (f₀))) (i : ℕ) (d : ℕᵒᵖ) :
    IsFiniteTypeLocallyConstant (characterOrder ι ψ) (Spec (.of (R₁))).smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (characterOrder ι ψ) (sp (β))).obj
        ((@markedOrderCompactRows k (R₀) _ _ _ (principalScalar) _ (v₀) (w₀) _ (T₀) ι ψ et J i).obj d)) := by
  have : IsNoetherianRing (cm (R₁)) := inferInstanceAs (IsNoetherianRing (Localization.Away _))
  have : IsNoetherian (Spec (.of (cm (R₁)))) := isNoetherian_Spec.mpr inferInstance
  let : Algebra k (R₀) := principalScalar
  have base (c : k) : (β) (algebraMap k (R₀) c) = algebraMap k (R₁) c :=
    (baseChartRingMap_algebraMap (R:=K) (S:=Ω) (A:=R₀) (A':=R₁) (polynomialPrincipalChartEquiv I Q.asIdeal model g) (algebraMap k K c)).trans
      (congrArg (algebraMap Ω (R₁)) (IsScalarTower.algebraMap_apply k K Ω c).symm)
  have unit' : IsUnit (unit (R₁)) := IsLocalization.Away.algebraMap_isUnit (S:=cm (R₁)) (X (w₀))
  have two : IsUnit (2 : cm (R₁)) := by simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k (cm (R₁)))
  let et' := (cover_finiteEtale (unit (R₁)) unit' two).1
  let K₁ := J.baseChange (markedChartBaseChange_isPullback (w₀) (β))
  let rows := selectedMarkedOrderRows_baseChange (v₀) (w₀) (T₀) et (β) base (T₁) et'
    (principalGraphTree_scalarExtension I Q.asIdeal g model (n+2) T U matchTree) J ι ψ odd (i:ℤ)
  have lc := markedGraph_lisseCompactRows A s θ Q (D₀) U odd tree masks ι ψ data K₁ et' i d
  apply isFiniteTypeLocallyConstant_congr _ _ (rows.app d).symm
  exact lc

end DimensionGrowth.Deligne
