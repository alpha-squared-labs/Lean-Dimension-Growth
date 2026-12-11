/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationRawMask
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedSelectorRestrictions
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierJointEquationDegrees

/-! The canonical cut of the original graph has a constant decision at
each branch on every actual mask after further change of parameter base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph BettiIncidenceBaseChange Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {p n b : ℕ} (A : Phase k p n) (s : IntegralPatternFormat b)
    (θ : IntegralPatternRing (p+n+2) b s →+* Alg k) (Q : PrimeSpectrum (Poly (Alg k) p)) (D : Poly (Alg k) p)
    {S : Type} [CommRing S] (β : (Poly (Alg k) p ⧸ Q.asIdeal) →+* S)
    (T : OpenClosedCut (Spec (.of (Poly (Poly (Alg k) p ⧸ Q.asIdeal) (n+2)))))
local notation "α" => β.comp ((Ideal.Quotient.mk Q.asIdeal).comp (MvPolynomial.map θ))
local notation "M" => originalGraphAmbientMap (n+2) (α)
local notation "j" => markedChartOpen S ((1 : Fin 2).natAdd n)
local notation "row" i:arg => integralPatternTest s (p+n+2) i
local notation "tr" => (T.pull (componentSelectorFibreMap (n+2) β)).pull (j)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

theorem scaledCell_selectorDecisions (tree : ComponentGraphSelector A s θ Q D T)
    (a : Finset (Fin s.1.val)) {V : Scheme.{0}} (v : V ⟶ Spec (.of (markedChartRing S ((1 : Fin 2).natAdd n))))
    (range : Set.range v = {y | ∀ i : Fin s.1.val, i ∈ a ↔ row i ∈ (((j) ≫ sp (M)) y).asIdeal}) :
    ∀ O ∈ (tr).opens, (∀ x, v x ∈ O) ∨ (∀ x, v x ∉ O) := by
  classical
  intro O ho
  rw [OpenClosedCut.opens_pull] at ho
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp ho
  rw [OpenClosedCut.opens_pull] at hU
  obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨subset,decides⟩ := tree.1 P hP
  have criterion (x : V) : v x ∉ (j) ⁻¹ᵁ ((componentSelectorFibreMap (n+2) β) ⁻¹ᵁ P) ↔ subset ⊆ a := by
    change (componentSelectorFibreMap (n+2) β) ((j) (v x)) ∉ P ↔ _
    rw [decides]
    have full : ∀ i : Fin s.1.val, i ∈ a ↔ row i ∈ (((j) ≫ sp (M)) (v x)).asIdeal :=
      range.le (Set.mem_range_self x)
    apply forall_congr'
    intro i
    apply forall_congr'
    intro _
    rw [full i]
    change MvPolynomial.map β (MvPolynomial.map (Ideal.Quotient.mk Q.asIdeal)
      (jointAsFibre (Alg k) p (n+2) (MvPolynomial.map θ (row i)))) ∈ ((j) (v x)).asIdeal ↔
      (M) (row i) ∈ ((j) (v x)).asIdeal
    rw [← jointAsFibre_map (p:=p) (n:=n+2) θ (row i),map_map,map_map]
    rfl
  by_cases h : subset ⊆ a
  · exact .inr (fun x ↦ (criterion x).mpr h)
  · exact .inl (fun x ↦ not_not.mp (fun bad ↦ h ((criterion x).mp bad)))
end DimensionGrowth.Fourier
