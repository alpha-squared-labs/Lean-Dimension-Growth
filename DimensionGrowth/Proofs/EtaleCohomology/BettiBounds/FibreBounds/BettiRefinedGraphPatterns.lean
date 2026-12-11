/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiBoundedPhaseTowers
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphCoordinateRing

/-! The original selector tests refine the bounded affine graph charts.
The phase and unit remain coordinate functions on every refinement. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Finset Topology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open FourierConstructibleCurve ConstructiblePhaseModel EllipticArtinSchreier
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Adjoining prescribed tests to a bounded Boolean presentation
preserves the support and gives explicit bounds for the new patterns. -/
theorem boundedRefinedPatterns {K : Type} [Field K] {m b c : ℕ} {S : Set (Vec K m)}
    (cx : complexity S b) (u : Finset (Poly K m)) (num : u.card ≤ c)
    (low : ∀ f ∈ u, f.totalDegree ≤ c) :
    ∃ (v : Finset (Poly K m)) (zs : Finset (Finset (Poly K m))),
      u ⊆ v ∧ v.card ≤ b*b+c ∧ (∀ f ∈ v, f.totalDegree ≤ max b c) ∧
      zs ⊆ v.powerset ∧ zs.card ≤ 2^(b*b+c) ∧ ∀ x, x ∈ S ↔ zeroPattern v x ∈ zs := by
  obtain ⟨a, accepted, size, degree, _, _, rule⟩ := boundedZeroPatterns cx
  let v := a ∪ u
  let zs := v.powerset.filter fun z ↦ a ∩ z ∈ accepted
  have card : v.card ≤ b*b+c := (card_union_le ..).trans (Nat.add_le_add size num)
  refine ⟨v, zs, subset_union_right, card, ?_, filter_subset ..,
    (card_le_card (filter_subset ..)).trans ((card_powerset v).le.trans (Nat.pow_le_pow_right (by decide) card)), ?_⟩
  · intro f hf
    exact (mem_union.mp hf).elim (fun h ↦ (degree f h).trans (le_max_left ..))
      (fun h ↦ (low f h).trans (le_max_right ..))
  · intro x
    have eq : a ∩ zeroPattern v x = zeroPattern a x := by
      ext f
      simp [zeroPattern, v]
      tauto
    rw [rule x]
    change _ ↔ _ ∈ v.powerset.filter _
    rw [mem_filter, mem_powerset, eq]
    exact ⟨fun h ↦ ⟨filter_subset .., h⟩, And.right⟩

variable {k : Type} [Field k] {n b c : ℕ} (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "A" => fourierComponentRing S
local notation "π" => Spec.map (CommRingCat.ofHom (projectionPull S P Q).toRingHom)
local notation "Λ" => Integral k
local notation "pb" g:arg => arithmeticPullback g (ModuleCat.{0} (Λ))

/-- Each refined graph pattern decides the full coefficient tower on
the source or unit chart. A single inverse coordinate presents its
affine equations, uniformly even for high-degree phase representatives. -/
theorem boundedGraphTowerPatterns (cx : complexity (G) b) {X : Scheme.{0}} (f : X ⟶ Spec (.of (A)))
    (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (L : ModSheaf X (Λ) ⥤ ModSheaf X (Λ))
    (t : Finset (Poly (Alg k) n)) (size : t.card ≤ c) (degree : ∀ p ∈ t, p.totalDegree ≤ c)
    (decides : decidesPhaseTower f D L t) :
    ∃ (v : Finset (Poly (Alg k) (n+2))) (zs : Finset (Finset (Poly (Alg k) (n+2)))),
      v.card ≤ b*b+c ∧ zs.card ≤ 2^(b*b+c) ∧
      fourierSchemeDomain (G) cx = {p | primePattern (G) v p ∈ zs} ∧
      (∀ z ∈ zs, (patternEquations v z).card ≤ b*b+c+1 ∧
        ∀ h ∈ patternEquations v z, h.totalDegree ≤ max (max b c) (1+(b*b+c)*max b c)) ∧
      ∀ {Y : Scheme.{0}} [IsNoetherian Y] (g : Y ⟶ X) (j : Y ⟶ Spec (.of (fourierComponentRing (G))))
        (_overPoint : ∀ y : Y, f (g y) = (π) (j y)) (z : Finset (Poly (Alg k) (n+2))),
        (∀ y : Y, primePattern (G) v (j y) = z) →
        Nonempty (((D ⋙ L) ⋙ pb g) ≅ (D ⋙ pb g)) ∨ IsZero ((D ⋙ L) ⋙ pb g) := by
  let lift := rename (R := Alg k) (Fin.castAdd 2 : Fin n → Fin (n+2))
  obtain ⟨v,zs,sub,num,low,within,count,rule⟩ := boundedRefinedPatterns cx (t.image lift)
    (card_image_le.trans size) (fun h hh ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hh
      exact (totalDegree_rename_le ..).trans (degree p hp))
  refine ⟨v,zs,num,count,primePattern_domain (G) v cx zs within rule,?_,?_⟩
  · intro z hz
    have le := mem_powerset.mp (within hz)
    refine ⟨(patternEquations_card v z le).trans (Nat.add_le_add_right num 1), fun h hh ↦ ?_⟩
    exact (patternEquations_degree v z low le h hh).trans
      (max_le_max_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) 1))
  · intro Y _ g j overPoint z profile
    apply decides g
    intro h hh
    have inV : lift h ∈ v := sub (mem_image_of_mem lift hh)
    have iffMem (y : Y) : Ideal.Quotient.mk (vanishingIdeal (Alg k) S) h ∈ (f (g y)).asIdeal ↔ lift h ∈ z := by
      rw [overPoint y, ← profile y]
      change _ ↔ lift h ∈ v.filter _
      rw [mem_filter, and_iff_right inV]
      rfl
    by_cases hit : lift h ∈ z
    · exact .inl fun y ↦ (iffMem y).mpr hit
    · exact .inr fun y ↦ mt (iffMem y).mp hit

end DimensionGrowth.BettiPhaseGraph
