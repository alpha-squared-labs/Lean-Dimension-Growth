/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalMaskCompactExcision
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderMaskPullback
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalMaskOrderRows
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderFiniteRows

/-! Compact lissity for the selected signed tower, assembled from the
actual parameter cells, their phase and unit coordinates and the selector tests. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteColimits
  baseScalar cellExtension cellScalar cellTower
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {b p n : ℕ} (s : IntegralPatternFormat b) {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
local notation "rows" => IntegralPatternRing (p+n+2) b s
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "keep" => integralSignedGraphParameterIndex p n
local notation "baseRing" => Localization.Away (Ideal.Quotient.mk Q.asIdeal h)
local notation "baseX" => Spec (.of (baseRing))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "cellMap" a:arg => principalEquationPolynomial (integralSignedCellIdeal s (p+n+2) a)
  (integralSignedCellDenominator s (p+n+2) a (weight))
local notation "src" a:arg => originalParameterCellInclusion s a θ Q h
local notation "T₀" a:arg => originalParameterCellRing s a θ Q h
local notation "base" a:arg => (originalParameterCellMap s a θ Q h).comp (Polynomial.C : baseRing →+* Polynomial (baseRing))
local notation "α" => originalComponentParameterMap s θ Q h
local notation "proj" => sp (rename (R:=rows) (keep)).toRingHom
local notation "W" => originalSignedGraphWeightOpen p n s
local notation "row" i:arg => integralPatternTest s (p+n+2) i

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra k R] [IsReduced (Spec (.of R))]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))]
    (r u : R) (T : Deligne.OpenClosedCut (Spec (.of R))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (eu : Algebra.Etale R (Cover u)) (odd : ringChar k ≠ 2)
local notation "X" => Spec (.of R)
local notation "O" => ↥(characterOrder ι ψ)
local notation "D₀" => selectedOrderDiagram r u T ι ψ eu
local notation "χ" a:arg j:arg => (src a) (integralSignedCellCoordinate s (p+n+2) a (weight) j)
local notation "add" a:arg => χ a ((0 : Fin 2).natAdd (p+n))
local notation "sign" a:arg => χ a (weight)
local notation "et" a:arg => (cover_finiteEtale (sign a) ((integralSignedCell_units s (p+n+2) a (weight)).2.map (src a))
  (by simpa only [map_ofNat] using (integralSignedCell_units s (p+n+2) a (weight)).1.map (src a))).1

include odd in
/-- The selected rows of compact cohomology are locally constant of finite
type over the character order on the given parameter open. Empty raw cells
and discarded selector leaves contribute zero in all degrees. -/
theorem selectedOrderCohomology_lisseOfOriginalMasks (c : (X) ⟶ (W).toScheme) (f : (X) ⟶ (baseX))
    (ambient : IsPullback c f ((W).ι ≫ proj) (sp (α))) (C : CompactificationOf (Over.mk f))
    (data : ∀ a ∈ s.2, originalParameterCellOrderData s a θ Q h ι ψ)
    (coords : ∀ (a : Finset (Fin s.1.val)) [Nontrivial (T₀ a)] (v : Spec (T₀ a) ⟶ (X)),
      v ≫ c ≫ (W).ι = (sp (src a)) ≫ sp (cellMap a) → v ≫ f = sp (base a) →
      Set.range v = {y | ∀ i : Fin s.1.val, i ∈ a ↔ row i ∈ ((c ≫ (W).ι) y).asIdeal} →
      ∃ φ : R →+* (T₀ a), sp φ = v ∧ (∀ x : k, φ (algebraMap k R x) = algebraMap k (T₀ a) x) ∧
        φ r = add a ∧ φ u = sign a ∧
        (∀ U ∈ T.opens, (∀ y, v y ∈ U) ∨ (∀ y, v y ∉ U)) ∧ ((∀ y, v y ∈ T.support) → a ∈ s.2))
    (i : ℕ) (d : ℕᵒᵖ) :
    IsFiniteTypeLocallyConstant (O) (baseX).smallEtaleTopology
      (PhasePair.relativeCompactCohomology (O) f C ((D₀).obj d) (i:ℤ)) := by
  let F := (D₀).obj d
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  let whole := PhasePair.relativeCompactCohomology (O) f C F (i : ℤ)
  apply isFiniteTypeLocallyConstant_congr _ _ ((etaleModuleInverseImageIdIso.{0,0} (O) (baseX)).app whole)
  apply lisseCompact_of_cells (O) (𝟙 (baseX)) s.1.val f C ((DerivedCategory.Plus.singleFunctor _ 0).obj F)
    (fun j ↦ (c ≫ (W).ι) ⁻¹ᵁ PrimeSpectrum.basicOpen (row j)) _ (i:ℤ)
  apply lisseCompactOnCells_of_originalParameterCells s θ Q h c f ambient C (O) F
  intro a v vc vf range G
  let P := etaleModuleInverseImage.{0,0} (O) v
  let S := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (O) (Spec (T₀ a))) 0
  have ann := coefficientAnnihilator_map (P ⋙ S) (selectedOrderDiagram_exponent r u T ι ψ eu d)
  refine ⟨isTorsionPlus_of_nsmul_id_eq_zero _ (2^(d.unop+1)) (pow_pos (by decide) _) ann,?_⟩
  intro J q
  let H₀ := S ⋙ derivedLowerShriek.{0,0} (sp (base a)) J (O) ⋙ DerivedCategory.Plus.homologyFunctor _ q
  have vanish (z : IsZero G) : IsFiniteTypeLocallyConstant (O) (baseX).smallEtaleTopology (H₀.obj G) :=
    isFiniteTypeLocallyConstant_congr _ _ (H₀.map_isZero z).isoZero.symm (isFiniteTypeLocallyConstant_zero _ _)
  cases subsingleton_or_nontrivial (T₀ a) with
  | inl empty =>
    have : IsEmpty (Spec (T₀ a)) := inferInstanceAs (IsEmpty (PrimeSpectrum (T₀ a)))
    exact vanish (isZero_etaleModules_of_isEmpty (O) _ G)
  | inr inhabited =>
    obtain ⟨φ,fac,sc,ph,wt,tests,accept⟩ := coords a v vc vf range
    subst v
    have := originalParameterCell_isNoetherian s a θ Q h
    rcases selectedOrderDiagram_maskPullback φ sc r u (add a) (sign a) ph wt eu (et a) T ι ψ odd tests with yes | no
    · have localOn := originalParameterCellOrderData.compactOrderLisse (p:=p) (n:=n) (k:=k) (K:=K)
          s a θ Q h ι ψ (data a (accept yes.1)) J d.unop q
      exact isFiniteTypeLocallyConstant_congr _ _ (H₀.mapIso (yes.2 d).some.symm) localOn
    · exact vanish (no.2 d)

end DimensionGrowth.Fourier
