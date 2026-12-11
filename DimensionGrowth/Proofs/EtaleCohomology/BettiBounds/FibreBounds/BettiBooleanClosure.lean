/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiUniformChartClosure
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

/-! Polynomial tests for Boolean loci in affine space, their closures
and their interiors relative to their own closures. -/
public noncomputable section
open MvPolynomial Finset Topology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

variable {k : Type} [Field k] {n : ℕ}
local notation "P" => MvPolynomial (Fin n) k
local notation "X₀" => PrimeSpectrum P

/-- Membership only depends on which polynomials of a bounded list
belong to the given prime. -/
@[expose] def polynomialTests (S : Set X₀) (b : ℕ) : Prop :=
  ∃ t : Finset P, t.card ≤ b ∧ (∀ f ∈ t, f.totalDegree ≤ b) ∧
    ∀ p q : X₀, (∀ f ∈ t, f ∈ p.asIdeal ↔ f ∈ q.asIdeal) → (p ∈ S ↔ q ∈ S)

private theorem tests_compl {S : Set X₀} {b} (h : polynomialTests S b) : polynomialTests Sᶜ b := by
  obtain ⟨t, size, degree, same⟩ := h
  exact ⟨t, size, degree, fun p q h ↦ not_congr (same p q h)⟩

private theorem tests_inter {S T : Set X₀} {a b} (h : polynomialTests S a) (h' : polynomialTests T b) :
    polynomialTests (S ∩ T) (a+b) := by
  obtain ⟨s, size, ds, same⟩ := h
  obtain ⟨t, size', dt, same'⟩ := h'
  refine ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add size size'), ?_, ?_⟩
  · intro f hf
    exact (mem_union.mp hf).elim (fun h ↦ (ds f h).trans (Nat.le_add_right ..))
      (fun h ↦ (dt f h).trans (Nat.le_add_left ..))
  · intro p q eq
    exact and_congr (same p q fun f h ↦ eq _ (mem_union_left _ h))
      (same' p q fun f h ↦ eq _ (mem_union_right _ h))

private def cell (t z : Finset P) := {p : X₀ | t.filter (· ∈ p.asIdeal) = z}

private theorem cell_eq (t z : Finset P) (sub : z ⊆ t) :
    cell t z = PrimeSpectrum.zeroLocus (z : Set P) ∩
      (PrimeSpectrum.basicOpen (∏ f ∈ t \ z, f) : Set X₀) := by
  ext p
  change (t.filter (· ∈ p.asIdeal) = z) ↔
    ((z : Set P) ⊆ p.asIdeal ∧ (∏ f ∈ t \ z, f) ∉ p.asIdeal)
  rw [p.isPrime.prod_mem_iff]
  constructor
  · intro eq
    constructor
    · intro f hf
      exact (mem_filter.mp (eq ▸ hf)).2
    · rintro ⟨f, ht, zero⟩
      exact (mem_sdiff.mp ht).2 (eq ▸ mem_filter.mpr ⟨(mem_sdiff.mp ht).1, zero⟩)
  · rintro ⟨yes, no⟩
    ext f
    exact ⟨fun hf ↦ by
      by_contra bad
      exact no ⟨f, mem_sdiff.mpr ⟨(mem_filter.mp hf).1, bad⟩, (mem_filter.mp hf).2⟩,
      fun hf ↦ mem_filter.mpr ⟨sub hf, yes hf⟩⟩

/-- The accepted patterns as a subset of the full affine spectrum. -/
@[expose] def polynomialPatternLocus (t : Finset P) (accepted : Finset (Finset P)) : Set X₀ :=
  {p | t.filter (· ∈ p.asIdeal) ∈ accepted}

theorem polynomialPatternLocus_constructible (t : Finset P) (zs : Finset (Finset P))
    (sub : zs ⊆ t.powerset) : IsConstructible (polynomialPatternLocus t zs) := by
  have eq : polynomialPatternLocus t zs = ⋃ z ∈ zs, cell t z := by
    ext p
    simp [polynomialPatternLocus, cell]
  rw [eq]
  apply IsConstructible.biUnion zs.finite_toSet
  intro z hz
  rw [cell_eq t z (mem_powerset.mp (sub hz))]
  have closed : PrimeSpectrum.zeroLocus (z : Set P) = ⋂ f ∈ z, (PrimeSpectrum.basicOpen f : Set X₀)ᶜ := by
    ext p
    simp [PrimeSpectrum.mem_zeroLocus, Set.subset_def]
  rw [closed]
  exact (IsConstructible.biInter z.finite_toSet (fun f _ ↦ PrimeSpectrum.isConstructible_basicOpen.compl)).inter
    PrimeSpectrum.isConstructible_basicOpen

theorem polynomialPatternLocus_tests (t : Finset P) (zs : Finset (Finset P)) {b : ℕ}
    (num : t.card ≤ b) (deg : ∀ f ∈ t, f.totalDegree ≤ b) :
    polynomialTests (polynomialPatternLocus t zs) b := by
  refine ⟨t, num, deg, fun p q same ↦ ?_⟩
  have eq : t.filter (· ∈ p.asIdeal) = t.filter (· ∈ q.asIdeal) :=
    Finset.filter_congr fun f hf ↦ same f hf
  change _ ∈ zs ↔ _ ∈ zs
  rw [eq]

/-- The number and degrees of tests for the closure are uniform in
the whole Boolean rule and in the coefficient field. -/
theorem polynomialTests_closure_uniform (n b : ℕ) :
    ∃ c : ℕ, ∀ (k : Type) [Field k] (S : Set (PrimeSpectrum (MvPolynomial (Fin n) k))),
      polynomialTests S b → polynomialTests (closure S) c := by
  classical
  choose D bound using fun m ↦ uniformChartClosure n m (b + b*b)
  let C := (range (b+1)).sup D
  refine ⟨2^b*C+C, fun k _ S h ↦ ?_⟩
  obtain ⟨t, count, deg, same⟩ := h
  let accepted := t.powerset.filter fun z ↦ (S ∩ cell t z).Nonempty
  have present : S = ⋃ z ∈ accepted, cell t z := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · intro hp
      let z := t.filter (· ∈ p.asIdeal)
      exact ⟨z, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), p, hp, rfl⟩, rfl⟩
    · rintro ⟨z, ok, hp⟩
      obtain ⟨q, hq, hz⟩ := (mem_filter.mp ok).2
      apply (same q p ?_).mp hq
      intro f hf
      have eq := Finset.ext_iff.mp (hz.trans hp.symm) f
      simpa only [mem_filter, hf, true_and] using eq
  have piece (z : Finset (MvPolynomial (Fin n) k)) (hz : z ∈ accepted) :
      ∃ u : Finset (MvPolynomial (Fin n) k), u.card ≤ C ∧ (∀ f ∈ u, f.totalDegree ≤ C) ∧
        closure (cell t z) = PrimeSpectrum.zeroLocus (u : Set _) := by
    have sub := mem_powerset.mp (mem_filter.mp hz).1
    let e := z.equivFin.symm
    let E (i : Fin z.card) := (e i).val
    have cover : Set.range E = (z : Set _) := by
      ext f
      exact ⟨fun ⟨i, eq⟩ ↦ eq ▸ (e i).property,
        fun hf ↦ ⟨e.symm ⟨f,hf⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
    let g := ∏ f ∈ t \ z, f
    have dg : g.totalDegree ≤ b*b := calc
      _ ≤ ∑ f ∈ t \ z, f.totalDegree := totalDegree_finsetProd ..
      _ ≤ ∑ _f ∈ t \ z, b := sum_le_sum (fun f hf ↦ deg f (mem_sdiff.mp hf).1)
      _ ≤ b*b := by simpa using Nat.mul_le_mul_right b ((card_le_card sdiff_subset).trans count)
    obtain ⟨u, card, degree, eq⟩ := bound z.card k E g
      (fun i ↦ (deg _ (sub (e i).property)).trans (Nat.le_add_right ..)) (dg.trans (Nat.le_add_left ..))
    have le : D z.card ≤ C := le_sup (mem_range.mpr (Nat.lt_succ_of_le ((card_le_card sub).trans count)))
    exact ⟨u, card.trans le, fun f hf ↦ (degree f hf).trans le, by rwa [cell_eq t z sub, ← cover]⟩
  choose u size degree eq using piece
  let tests := accepted.attach.biUnion (fun z ↦ u z.val z.property)
  have number : accepted.card ≤ 2^b := (card_le_card (filter_subset ..)).trans
    ((card_powerset t).le.trans (Nat.pow_le_pow_right (by decide) count))
  refine ⟨tests, ?_, ?_, ?_⟩
  · apply le_trans (card_biUnion_le)
    apply le_trans (sum_le_sum (fun z _ ↦ size z.val z.property))
    simpa using (Nat.mul_le_mul_right C number).trans (Nat.le_add_right (2^b*C) C)
  · intro f hf
    obtain ⟨z, _, hz⟩ := mem_biUnion.mp hf
    exact (degree _ _ f hz).trans (Nat.le_add_left ..)
  · intro p q h
    rw [present, Finset.closure_biUnion]
    simp only [Set.mem_iUnion]
    apply exists_congr
    intro z
    apply exists_congr
    intro hz
    rw [eq z hz]
    exact forall_congr' fun f ↦ forall_congr' fun hf ↦
      h f (mem_biUnion.mpr ⟨⟨z,hz⟩, mem_attach .., hf⟩)

/-- The preimage in the closure of the complement of the boundary is
its relative interior. This ambient open has bounded polynomial tests. -/
theorem polynomialTests_markedOpen_uniform (n b : ℕ) :
    ∃ c : ℕ, ∀ (k : Type) [Field k] (S : Set (PrimeSpectrum (MvPolynomial (Fin n) k))),
      polynomialTests S b → polynomialTests (closure (closure S ∩ Sᶜ))ᶜ c := by
  obtain ⟨a, first⟩ := polynomialTests_closure_uniform n b
  obtain ⟨c, second⟩ := polynomialTests_closure_uniform n (a+b)
  exact ⟨c, fun k _ S h ↦ tests_compl (second k _ (tests_inter (first k S h) (tests_compl h)))⟩

end DimensionGrowth.BettiPhaseGraph
