/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiUniformSelector
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPhaseCoordinates
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalChartSelector

/-! The bounded selector used by the common additive and quadratic
geometric rank realizations. The complexity certificate is supplied
after the selector has been chosen. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections
set_option quotPrecheck false
variable {k R : Type} [Field k] [CommRing R] {n : ℕ} {X : Scheme.{0}}
local notation "P" => Poly k n
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat.{0} R)

/-- A specified finite family decides the cut on all source schemes. -/
def decidesCut (I : Ideal P) (π : X ⟶ Spec (.of (P ⧸ I))) (L : Sh ⥤ Sh) (t : Finset P) : Prop :=
    ∀ {Y : Scheme.{0}} (g : Y ⟶ X),
      (∀ f ∈ t, (∀ y : Y, Ideal.Quotient.mk I f ∈ (π (g y)).asIdeal) ∨
        (∀ y : Y, Ideal.Quotient.mk I f ∉ (π (g y)).asIdeal)) →
      ((∀ F, Nonempty ((arithmeticPullback g (ModuleCat.{0} R)).obj (L.obj F) ≅
        (arithmeticPullback g (ModuleCat.{0} R)).obj F)) ∨
       (∀ F, Limits.IsZero ((arithmeticPullback g (ModuleCat.{0} R)).obj (L.obj F))))

/-- Common bound for both components of the geometric realization. -/
def phaseSelectorBound (n b : ℕ) : ℕ := Deligne.canonicalChartTestBound n b

end DimensionGrowth.BettiPhaseGraph

namespace DimensionGrowth.ConstructiblePhaseModel
open BettiPhaseGraph EtaleCompactSections FourierConstructibleCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
variable (M : ConstructiblePhaseModel (k := k) S v)
local notation "Q" => fourierComponentRing S

theorem locus_eq_schemeDomain {b : ℕ} (cx : complexity S b) : M.locus = fourierSchemeDomain S cx := by
  apply Set.Subset.antisymm
  · exact fourierSchemeDomain_subset_of_closedPoints S M.constructible (fourierSchemeDomain_constructible _ cx)
      (fun x h ↦ (affinePoint_mem_fourierSchemeDomain S cx x).mpr ((M.membership x).mp h))
  · exact fourierSchemeDomain_subset_of_closedPoints S (fourierSchemeDomain_constructible _ cx) M.constructible
      (fun x h ↦ (M.membership x).mpr ((affinePoint_mem_fourierSchemeDomain S cx x).mp h))

/-- On a bounded support use its intrinsic open/closed tree. This fixes
the functor as well as its stalks, simultaneously on the entire tower. -/
def phaseChartSelector {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (.of (Q)))
    [IsOpenImmersion π] : Sheaf X.smallEtaleTopology (ModuleCat.{0} R) ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} R) := by
  classical
  exact if ∃ b, complexity S b then Deligne.chartSelector S π R else
    ((uniformAffineSelector n).choose_spec (R := R) S π _ (π.isConstructible_preimage M.constructible)
      (fun b cx ↦ congrArg (Set.preimage π) (M.locus_eq_schemeDomain cx))).choose

theorem phaseChartSelector_eq {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (.of (Q)))
    [IsOpenImmersion π] {b : ℕ} (cx : complexity S b) :
    M.phaseChartSelector (R := R) π = Deligne.chartSelector S π R := by
  simp only [phaseChartSelector,ite_eq_left (show ∃ b, complexity S b from ⟨b,cx⟩)]

theorem phaseChartSelector_spec {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (.of (Q)))
    [IsOpenImmersion π] :
    let W := π ⁻¹' M.locus
    let O : X.Opens := ⟨interior W,isOpen_interior⟩
    let L := M.phaseChartSelector (R := R) π
    L.Additive ∧ FourierFiniteCut L ∧
      (∀ F, FourierConstructibleStalks W F (L.obj F) ∧ Nonempty
        ((arithmeticPullback O.ι (ModuleCat.{0} R)).obj (L.obj F) ≅ (arithmeticPullback O.ι (ModuleCat.{0} R)).obj F)) ∧
      ∀ b, complexity S b → ∃ t : Finset (Poly (Alg k) n), t.card ≤ phaseSelectorBound n b ∧
        (∀ f ∈ t, f.totalDegree ≤ phaseSelectorBound n b) ∧ decidesCut (vanishingIdeal (Alg k) S) π L t := by
  classical
  dsimp only
  by_cases h : ∃ b, complexity S b
  · obtain ⟨b,cx⟩ := h
    rw [M.phaseChartSelector_eq π cx]
    have eq := M.locus_eq_schemeDomain cx
    refine ⟨inferInstance,Deligne.chartSelector_finite S π R,fun F ↦ ⟨?_,?_⟩,
      fun _ c ↦ Deligne.chartSelector_tests S π R c⟩
    · rw [eq]
      exact Deligne.chartSelector_stalks S π R cx F
    · exact Deligne.chartSelector_interior S π R cx _ (fun y ↦ eq ▸ y.property) F
  · let h₀ := (uniformAffineSelector n).choose_spec (R := R) S π _ (π.isConstructible_preimage M.constructible)
      (fun b cx ↦ congrArg (Set.preimage π) (M.locus_eq_schemeDomain cx))
    simp only [phaseChartSelector,ite_eq_right h]
    exact ⟨h₀.choose_spec.1,h₀.choose_spec.2.1,h₀.choose_spec.2.2.1,fun b cx ↦ (h ⟨b,cx⟩).elim⟩

/-- One choice simultaneously realizes the stalks, the entire marked
interior and polynomial tests bounded uniformly across supports. -/
theorem boundedChartSelector {R : Type} [CommRing R] {X : Scheme.{0}} (π : X ⟶ Spec (.of (Q)))
    [IsOpenImmersion π] :
    let W := π ⁻¹' M.locus
    let Sh := Sheaf X.smallEtaleTopology (ModuleCat.{0} R)
    let O : X.Opens := ⟨interior W, isOpen_interior⟩
    ∃ L : Sh ⥤ Sh, L.Additive ∧ FourierFiniteCut L ∧
      (∀ F, FourierConstructibleStalks W F (L.obj F) ∧ Nonempty
        ((arithmeticPullback O.ι (ModuleCat.{0} R)).obj (L.obj F) ≅ (arithmeticPullback O.ι (ModuleCat.{0} R)).obj F)) ∧
      ∀ b, complexity S b → ∃ t : Finset (Poly (Alg k) n), t.card ≤ phaseSelectorBound n b ∧
        (∀ f ∈ t, f.totalDegree ≤ phaseSelectorBound n b) ∧ decidesCut (vanishingIdeal (Alg k) S) π L t := by
  exact ⟨M.phaseChartSelector π,M.phaseChartSelector_spec π⟩

end DimensionGrowth.ConstructiblePhaseModel
