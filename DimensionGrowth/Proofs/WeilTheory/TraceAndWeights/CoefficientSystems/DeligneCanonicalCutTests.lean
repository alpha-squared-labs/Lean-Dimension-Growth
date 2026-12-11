/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalChartGeometry
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiBooleanClosure

/-! Uniform geometric polynomial tests for the open/closed cut obtained by
successively retaining the relative interior. The polynomials are only used
to bound the complexity of the fixed cut. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.Deligne
open BettiPhaseGraph CurveMarkedIdeal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
local notation "P" => Poly K n
local notation "A" => PrimeSpectrum (P)
local notation "cl" T:arg => zeroLocus K (vanishingIdeal K T)

omit [IsAlgClosed K] in
private theorem closureCons (W : Set A) : IsConstructible (closure W) :=
  ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible isClosed_closure.isOpen_compl).of_compl

/-- One bounded family of polynomial tests decides every open occurring
in the specified tree on the whole spectrum, including nonclosed points. -/
theorem canonicalSupportCut_tests (n d b : ℕ) :
    ∃ c : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] (S : Set (Vec K n)) (W : Set (PrimeSpectrum (Poly K n))),
      IsConstructible W → (∀ x, parameterPoint (aeval x) ∈ W ↔ x ∈ S) → polynomialTests W b →
      ∃ T : Finset (Poly K n), T.card ≤ c ∧ (∀ f ∈ T, f.totalDegree ≤ c) ∧
        ∀ O ∈ (canonicalSupportCut K S d).opens, ∀ p q : PrimeSpectrum (Poly K n),
          (∀ f ∈ T, f ∈ p.asIdeal ↔ f ∈ q.asIdeal) → (p ∈ O ↔ q ∈ O) := by
  induction d generalizing b with
  | zero =>
    exact ⟨0,fun K _ _ S W _ _ _ ↦ ⟨∅,by simp,by simp,by simp [canonicalSupportCut,OpenClosedCut.opens]⟩⟩
  | succ d ih =>
    obtain ⟨a,ca⟩ := polynomialTests_closure_uniform n b
    obtain ⟨e,ce⟩ := polynomialTests_closure_uniform n (a+b)
    obtain ⟨h,ch⟩ := ih (b+e)
    refine ⟨a+e+h,?_⟩
    intro K _ _ S W cons pts test
    let B := closure W \ W
    have testZ := ca K W test
    have testB : polynomialTests B (a+b) := tests_inter testZ (tests_compl test)
    have testC := ce K B testB
    have consB : IsConstructible B := (closureCons W).sdiff cons
    have ptsZ := closure_of_coordinates W cons S pts
    have ptsB (x : Vec K n) : parameterPoint (aeval x) ∈ B ↔ x ∈ ((zeroLocus K (vanishingIdeal K S)) \ S) := by
      change (_ ∈ closure W ∧ _ ∉ W) ↔ _
      rw [ptsZ]
      exact Iff.and Iff.rfl (not_congr (pts x))
    have ptsC := closure_of_coordinates B consB ((zeroLocus K (vanishingIdeal K S)) \ S) ptsB
    have ptsR (x : Vec K n) : parameterPoint (aeval x) ∈ W ∩ closure B ↔ x ∈ supportRemainder S := by
      rw [ptsC]
      exact Iff.and (pts x) Iff.rfl
    obtain ⟨t,ht,dt,ct⟩ := ch K (supportRemainder S) (W ∩ closure B) (cons.inter (closureCons B)) ptsR (tests_inter test testC)
    obtain ⟨u,hu,du,cu⟩ := testZ
    obtain ⟨v,hv,dv,cv⟩ := testC
    refine ⟨u ∪ v ∪ t,(Finset.card_union_le ..).trans (Nat.add_le_add ((Finset.card_union_le ..).trans (Nat.add_le_add hu hv)) ht),?_,?_⟩
    · intro f hf
      rcases Finset.mem_union.mp hf with huv | hft
      · rcases Finset.mem_union.mp huv with hfu | hfv
        · have := du f hfu
          omega
        · have := dv f hfv
          omega
      · have := dt f hft
        omega
    · intro O hO p q same
      simp only [canonicalSupportCut,OpenClosedCut.opens,Finset.empty_union,Finset.mem_insert] at hO
      rcases hO with rfl | rfl | ht
      · change p ∈ (supportExterior K S).1 ↔ q ∈ (supportExterior K S).1
        rw [supportExterior_set,← ptsZ]
        exact not_congr (cu p q fun f hf ↦ same f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
      · change p ∈ (supportExterior K ((zeroLocus K (vanishingIdeal K S)) \ S)).1 ↔ q ∈ (supportExterior K ((zeroLocus K (vanishingIdeal K S)) \ S)).1
        rw [supportExterior_set,← ptsC]
        exact not_congr (cv p q fun f hf ↦ same f (Finset.mem_union_left _ (Finset.mem_union_right _ hf)))
      · exact ct O ht p q fun f hf ↦ same f (Finset.mem_union_right _ hf)

end DimensionGrowth.Deligne
