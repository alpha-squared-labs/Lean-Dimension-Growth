/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior

/-! A single selector for a fixed affine phase domain, uniformly
stratified by polynomial tests, including on its marked interior. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Finset Topology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections FourierConstructibleCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The bound depends on the ambient dimension and the complexity.
The functor is chosen for the support before its complexity certificate.
Each scheme on which the tests are constant sees either the original
coefficient sheaf everywhere or zero everywhere. -/
theorem uniformAffineSelector (n : ℕ) :
    ∃ D : ℕ → ℕ, ∀ {k R : Type} [Field k] [IsAlgClosed k] [CommRing R]
      (S : Set (Vec k n)) {X : Scheme.{0}} (π : X ⟶ Spec (.of (fourierComponentRing S)))
      [IsOpenImmersion π] (W : Set X) (_cons : IsConstructible W)
      (_comp : ∀ b (cx : complexity S b), W = π ⁻¹' fourierSchemeDomain S cx),
      let Sh := Sheaf X.smallEtaleTopology (ModuleCat.{0} R)
      let O : X.Opens := ⟨interior W, isOpen_interior⟩
      ∃ L : Sh ⥤ Sh, L.Additive ∧ FourierFiniteCut L ∧
        (∀ F, FourierConstructibleStalks W F (L.obj F) ∧
          Nonempty ((arithmeticPullback O.ι (ModuleCat.{0} R)).obj (L.obj F) ≅
            (arithmeticPullback O.ι (ModuleCat.{0} R)).obj F)) ∧
        ∀ b, complexity S b → ∃ t : Finset (Poly k n), t.card ≤ D b ∧
          (∀ f ∈ t, f.totalDegree ≤ D b) ∧ ∀ {Y : Scheme.{0}} (g : Y ⟶ X),
          (∀ f ∈ t, (∀ y : Y, Ideal.Quotient.mk (vanishingIdeal k S) f ∈ (π (g y)).asIdeal) ∨
            (∀ y : Y, Ideal.Quotient.mk (vanishingIdeal k S) f ∉ (π (g y)).asIdeal)) →
          ((∀ F, Nonempty ((arithmeticPullback g (ModuleCat.{0} R)).obj (L.obj F) ≅
            (arithmeticPullback g (ModuleCat.{0} R)).obj F)) ∨
           (∀ F, Limits.IsZero ((arithmeticPullback g (ModuleCat.{0} R)).obj (L.obj F)))) := by
  classical
  choose C interiorTests using uniformMarkedInterior n
  refine ⟨fun b ↦ b*b + b + C b, ?_⟩
  intro k R _ _ _ S X π _ W cons comp Sh O
  obtain ⟨L, add, finite, marked, cases⟩ :=
    uniformMarkedSelector (R := R) S π W cons comp O interior_subset
  refine ⟨L, add, finite, marked, fun b cx ↦ ?_⟩
  obtain ⟨t, zs, size, deg, _, _, keep⟩ := cases b cx
  obtain ⟨a, num, low, interiorOn⟩ := interiorTests b k S cx
  refine ⟨t ∪ a, ((card_union_le ..).trans (Nat.add_le_add size num)).trans (Nat.add_le_add_right (Nat.le_add_right _ _) _), ?_, ?_⟩
  · intro f hf
    rcases mem_union.mp hf with h | h
    · exact (deg f h).trans ((Nat.le_add_left b (b*b)).trans (Nat.le_add_right (b*b+b) (C b)))
    · exact (low f h).trans (Nat.le_add_left ..)
  · intro Y g tested
    let z := t.filter fun f ↦ ∀ y : Y, Ideal.Quotient.mk (vanishingIdeal k S) f ∈ (π (g y)).asIdeal
    have same (y : Y) : primePattern S t (π (g y)) = z := by
      apply Finset.filter_congr
      intro f hf
      rcases tested f (mem_union_left _ hf) with on | off
      · exact iff_of_true (on y) on
      · exact iff_of_false (off y) (fun h ↦ off y (h y))
    have side : (∀ y : Y, g y ∈ O) ∨ (∀ y : Y, g y ∉ O) := by
      by_cases h : ∃ y : Y, g y ∈ O
      · obtain ⟨y, hy⟩ := h
        left
        intro x
        change g x ∈ interior W
        change g y ∈ interior W at hy
        rw [comp b cx] at hy ⊢
        apply (interiorOn X π (g y) (g x) ?_).mp hy
        intro f hf
        rcases tested f (mem_union_right _ hf) with on | off
        · exact iff_of_true (on y) (on x)
        · exact iff_of_false (off y) (off x)
      · exact .inr fun y hy ↦ h ⟨y,hy⟩
    have on := keep g z (filter_subset ..) same side
    by_cases yes : z ∈ zs
    · exact .inl fun F ↦ (on F).1 yes
    · exact .inr fun F ↦ (on F).2 yes

end DimensionGrowth.BettiPhaseGraph
