/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformGraphSelectorCells
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedMaskCoordinates
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedGraphParameterLabels

/-! The selector on the marked parameter chart recovers the original
geometric fibre and has constant decisions along each actual mask immersion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph BettiIncidenceBaseChange Deligne FiniteParameterChart
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {p n F : ℕ} (A : Phase k p n) (s : IntegralPatternFormat F)
local notation "K" => Alg k
local notation "B₀" => IntegralPatternRing (p+n+2) F s
variable (θ : IntegralPatternRing (p+n+2) F s →+* Alg k) (Q : PrimeSpectrum (Poly (Alg k) p)) (D : Poly (Alg k) p)
local notation "L" => Poly (K) p ⧸ Q.asIdeal
local notation "S₀" => Localization.Away (Ideal.Quotient.mk Q.asIdeal D)
local notation "q" => Ideal.Quotient.mk Q.asIdeal
local notation "η" => algebraMap (L) (S₀)
local notation "w" => (1 : Fin 2).natAdd n
local notation "X₀" => markedChartRing (S₀) (w)
local notation "sp" g:arg => Spec.map (CommRingCat.ofHom g)
local notation "fibre" g:arg => componentSelectorFibreMap (n+2) g
local notation "in₀" => markedChartOpen (S₀) (w)
local notation "W" => originalSignedGraphWeightOpen p n s
local notation "M₀" => originalGraphAmbientMap (n+2) (originalComponentParameterMap s θ Q D)
variable (T : OpenClosedCut (Spec (.of (Poly (Poly (Alg k) p ⧸ Q.asIdeal) (n+2))))) (tree : ComponentGraphSelector A s θ Q D T)
local notation "T₀" => T.pull (fibre (η))

include tree in
/-- Each of the specified points of the principal open sees the full
canonical cut on its graph with the two original functions. -/
theorem markedSelector_fibre (z : points Q.asIdeal D) :
    (T₀).pull (fibre (evaluation Q.asIdeal D z)) =
      canonicalSupportCut (K) (graph (A.domain z.val) (A.value z.val) (A.unit z.val)) ((n+2)+1) := by
  let e := evaluation Q.asIdeal D z
  let ρ := e.comp (η)
  have coords : ρ.comp (q) = eval z.val := by
    apply RingHom.ext
    intro f
    change evaluation Q.asIdeal D z ((η) ((q) f)) = _
    rw [FiniteParameterChart.evaluation, IsLocalization.Away.lift_eq]
    rfl
  have compose : (fibre e) ≫ (fibre (η)) = fibre ρ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (MvPolynomial.map_map (η) e)))
  rw [OpenClosedCut.pull_comp,compose]
  exact tree.2 z.val ρ coords z.property.2

local notation "row" i:arg => integralPatternTest s (p+n+2) i
local notation "poly" i:arg => jointAsFibre (K) p (n+2) (MvPolynomial.map θ (row i))

include tree in
/-- Every open of the relative fibre selector is constant on the entire
scheme-theoretic mask, including at its nonclosed points. -/
theorem markedSelector_mask (c : Spec (.of (X₀)) ⟶ (W).toScheme)
    (ambient : c ≫ (W).ι = (in₀) ≫ sp (M₀)) (a : Finset (Fin s.1.val))
    {V : Scheme.{0}} (v : V ⟶ Spec (.of (X₀)))
    (range : Set.range v = {y | ∀ i : Fin s.1.val, i ∈ a ↔ row i ∈ ((c ≫ (W).ι) y).asIdeal}) :
    ∀ O ∈ ((T₀).pull (in₀)).opens, (∀ x, v x ∈ O) ∨ (∀ x, v x ∉ O) := by
  classical
  intro O ho
  rw [OpenClosedCut.opens_pull] at ho
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp ho
  rw [OpenClosedCut.opens_pull] at hU
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨subset,decides⟩ := tree.1 P hP
  have criterion (x : V) : v x ∉ (in₀) ⁻¹ᵁ ((fibre (η)) ⁻¹ᵁ P) ↔ subset ⊆ a := by
    change ((fibre (η)) ((in₀) (v x))) ∉ P ↔ _
    rw [decides]
    have full : ∀ i : Fin s.1.val, i ∈ a ↔ row i ∈ ((c ≫ (W).ι) (v x)).asIdeal := range.le (Set.mem_range_self x)
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    rw [full i,ambient]
    change MvPolynomial.map (η) (MvPolynomial.map (q) (poly i)) ∈ ((in₀) (v x)).asIdeal ↔
      (M₀) (row i) ∈ ((in₀) (v x)).asIdeal
    rw [markedMask_polynomial s θ Q D]
  by_cases h : subset ⊆ a
  · exact .inr (fun x ↦ (criterion x).mpr h)
  · exact .inl (fun x ↦ not_not.mp (fun bad ↦ h ((criterion x).mp bad)))

end DimensionGrowth.Fourier
