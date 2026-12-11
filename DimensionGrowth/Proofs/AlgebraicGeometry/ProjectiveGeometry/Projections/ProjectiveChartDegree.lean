/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.LinearSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.RingTheory.Polynomial.HilbertPoly

/-! A projective degree bound for a constructible cone in a pivot chart.
Homogenize the equations of each affine chart at the pivot. Keep a
projective piece only when it meets the simultaneous open defined by the
pivot and the inequations. This removes components introduced at infinity. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

theorem ambientProjective_degreeCover (k : Type) [Field k] (N : ℕ) :
    projectiveDegreeCover (⊥ : Ideal (Poly k (N+1))) 1 := by
  have projective : IsProjectiveIdeal (⊥ : Ideal (Poly k (N+1))) :=
    ⟨fun f hf t ↦ by rw [Ideal.mem_bot.mp hf, map_zero]; exact Submodule.zero_mem _,
      Ideal.isPrime_bot, 0, fun h ↦ X_ne_zero _ (Ideal.mem_bot.mp h)⟩
  apply prime_degreeCover (d := N) _ projective _ (by decide)
  refine ⟨Polynomial.preHilbertPoly ℚ N 0, fun h ↦ ?_,
    Polynomial.natDegree_preHilbertPoly .., ?_, 0, fun t _ ↦ ?_⟩
  · have fact := congrArg Polynomial.leadingCoeff h
    exact N.factorial_ne_zero (by simpa [Polynomial.leadingCoeff_preHilbertPoly] using fact)
  · rw [Polynomial.leadingCoeff_preHilbertPoly, inv_mul_cancel₀ (by positivity)]
    rfl
  · rw [Polynomial.preHilbertPoly_eq_choose_add_sub ℚ N (by omega), Nat.sub_zero]
    congr 1
    let E := (AlgEquiv.quotientBot k (Poly k (N+1))).symm.toLinearEquiv
    rw [hilbertFunction, show (Ideal.Quotient.mkₐ k (⊥ : Ideal (Poly k (N+1)))).toLinearMap = E.toLinearMap from rfl,
      E.finrank_map_eq, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
      Nat.multichoose_eq, show N+1+t-1 = t+N by omega, Nat.choose_symm_add]

private def pivotForm (h : Fin n) (r : ℕ) (f : Poly k n) : Poly k n :=
  ∑ i ∈ Finset.range (f.totalDegree+1), homogeneousComponent i f * X h ^ (r-i)

private theorem pivotForm_hom (h : Fin n) {r : ℕ} {f : Poly k n} (hf : f.totalDegree ≤ r) :
    (pivotForm h r f).IsHomogeneous r := by
  apply IsHomogeneous.sum
  intro i hi
  have le : i ≤ r := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hf
  simpa only [Nat.add_sub_of_le le] using (homogeneousComponent_isHomogeneous i f).mul
    (isHomogeneous_X_pow (R := k) h (r-i))

private theorem pivotForm_at_one (h : Fin n) (r : ℕ) (f : Poly k n) (z : Vec k n) (hz : z h = 1) :
    eval z (pivotForm h r f) = eval z f := by
  simp only [pivotForm, map_sum, map_mul, map_pow, eval_X, hz, one_pow, mul_one]
  rw [← map_sum, sum_homogeneousComponent]

/-- Extend a polynomial test on the normalized affine chart to a homogeneous
test in the same projective coordinates. Its degree is the input degree. -/
theorem homogeneous_test_on_pivot (h : Fin n) (f : Poly k n) :
    ∃ F : Poly k n, F.IsHomogeneous f.totalDegree ∧ ∀ z : Vec k n, z h = 1 → eval z F = eval z f :=
  ⟨_, pivotForm_hom h le_rfl, pivotForm_at_one h _ f⟩

private theorem pivotForm_eq_zero (h : Fin n) {r : ℕ} {f : Poly k n} (hf : f.totalDegree ≤ r)
    (z : Vec k n) (hz : z h ≠ 0) :
    eval z (pivotForm h r f) = 0 ↔ eval ((z h)⁻¹ • z) f = 0 := by
  rw [← pivotForm_at_one h r f _ (show ((z h)⁻¹ • z) h = 1 by simp [hz]),
    (pivotForm_hom h hf).eval_smul, mul_eq_zero]
  simp [hz]

private def chartWindow (U : Chart k n) (h : Fin n) (r : ℕ) : Poly k n :=
  X h * (U.inequations.map (pivotForm h r)).prod

private theorem window_ne_zero (U : Chart k n) (h : Fin n) {r : ℕ}
    (deg : ∀ f ∈ U.inequations, f.totalDegree ≤ r) (z : Vec k n) :
    eval z (chartWindow U h r) ≠ 0 ↔ z h ≠ 0 ∧ ∀ f ∈ U.inequations, eval ((z h)⁻¹ • z) f ≠ 0 := by
  classical
  simp only [chartWindow, map_mul, eval_X, map_list_prod, List.map_map, mul_ne_zero_iff,
    ne_eq, List.prod_eq_zero_iff, List.mem_map, not_exists, not_and, Function.comp_apply]
  constructor
  · rintro ⟨nz, all⟩
    exact ⟨nz, fun f hf ↦ mt (pivotForm_eq_zero h (deg f hf) z nz).mpr (all f hf)⟩
  · rintro ⟨nz, all⟩
    exact ⟨nz, fun f hf ↦ mt (pivotForm_eq_zero h (deg f hf) z nz).mp (all f hf)⟩

/-- On a prime component a principal open tests vanishing on the entire
component. This includes primes over the algebraic closure of the base field. -/
theorem vanishingIdeal_le_prime_of_open [IsAlgClosed k] (P : Ideal (Poly k n)) (hp : P.IsPrime)
    (D : Poly k n) (nd : D ∉ P) (S : Set (Vec k n))
    (sub : ∀ z ∈ zeroLocus k P, eval z D ≠ 0 → z ∈ S) : vanishingIdeal k S ≤ P := by
  intro f hf
  apply (hp.mem_or_mem (x := D) (y := f) ?_).resolve_left nd
  rw [← (vanishingIdeal_zeroLocus_eq_radical (K := k) P).trans hp.radical]
  intro z hz
  change eval z (D*f) = 0
  rw [map_mul]
  by_cases hd : eval z D = 0
  · rw [hd, zero_mul]
  · exact mul_eq_zero_of_right _ (hf _ (sub _ hz hd))

private theorem chart_degreePieces [IsAlgClosed k] {N b : ℕ} (U : Chart k (N+1))
    (hu : U.bounded b) (h : Fin (N+1)) (S : Set (Vec k (N+1)))
    (sub : ∀ z : Vec k (N+1), z h ≠ 0 → (z h)⁻¹ • z ∈ U.carrier → z ∈ S) :
    ∃ l : List (Ideal (Poly k (N+1)) × ℕ × ℕ), (l.map (fun t ↦ t.2.2)).sum ≤ (b+1)^b ∧
      (∀ t ∈ l, vanishingIdeal k S ≤ t.1 ∧ IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧
        DimDegree t.1 t.2.1 t.2.2 ∧ X h ∉ t.1) ∧
      ∀ z : Vec k (N+1), z h ≠ 0 → (z h)⁻¹ • z ∈ U.carrier → ∃ t ∈ l, z ∈ zeroLocus k t.1 := by
  classical
  let r := b+1
  let forms := U.equations.map (pivotForm h r)
  let J : Ideal (Poly k (N+1)) := Ideal.span {g | g ∈ forms}
  let D := chartWindow U h r
  have eqdeg (f) (hf : f ∈ U.equations) : f.totalDegree ≤ r :=
    (hu.2 _ (List.mem_append_left _ hf)).trans (Nat.le_succ _)
  have ineqdeg (f) (hf : f ∈ U.inequations) : f.totalDegree ≤ r :=
    (hu.2 _ (List.mem_append_right _ hf)).trans (Nat.le_succ _)
  have hom (g) (hg : g ∈ forms) : g.IsHomogeneous r := by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact pivotForm_hom _ (eqdeg _ hf)
  have initial := (ambientProjective_degreeCover k N).formSections forms hom (Nat.succ_pos b)
  rw [bot_sup_eq, Nat.mul_one] at initial
  obtain ⟨all, total, props, cover⟩ := initial
  let l := all.filter (fun t ↦ D ∉ t.1)
  have chart (z : Vec k (N+1)) (nz : z h ≠ 0) :
      z ∈ zeroLocus k J ↔ ∀ f ∈ U.equations, eval ((z h)⁻¹ • z) f = 0 := by
    rw [show J = Ideal.span {g | g ∈ forms} from rfl, zeroLocus_span]
    change (∀ g ∈ U.equations.map (pivotForm h r), eval z g = 0) ↔ _
    simp only [List.forall_mem_map]
    exact forall₂_congr fun f hf ↦ pivotForm_eq_zero h (eqdeg f hf) z nz
  refine ⟨l, ?_, ?_, ?_⟩
  · have filterLe : (l.map (fun t ↦ t.2.2)).sum ≤ (all.map (fun t ↦ t.2.2)).sum := by
      dsimp only [l]
      clear l props cover total
      induction all with
      | nil => simp
      | cons a as ih =>
        by_cases ha : D ∉ a.1
        · simpa [ha] using Nat.add_le_add_left ih a.2.2
        · exact (by simpa [ha] using ih.trans (Nat.le_add_left _ a.2.2))
    exact filterLe.trans (total.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by
      simp only [forms, List.length_map]; have := hu.1; omega)))
  · intro t ht
    obtain ⟨mem, good⟩ := List.mem_filter.mp ht
    have nd : D ∉ t.1 := of_decide_eq_true good
    obtain ⟨le, prime, pos, deg⟩ := props t mem
    refine ⟨vanishingIdeal_le_prime_of_open _ prime.2.1 D nd S ?_, prime, pos, deg,
      fun mh ↦ nd (t.1.mul_mem_right _ mh)⟩
    intro z hz nz
    obtain ⟨piv, neq⟩ := (window_ne_zero U h ineqdeg z).mp nz
    exact sub z piv ⟨(chart z piv).mp (zeroLocus_anti_mono le hz), neq⟩
  · intro z nz hz
    have nonzero : z ≠ 0 := fun eq ↦ nz (congrFun eq h)
    obtain ⟨t, ht, mem⟩ := (cover z nonzero).mp ((chart z nz).mpr hz.1)
    have nd : D ∉ t.1 := fun HD ↦ ((window_ne_zero U h ineqdeg z).mpr ⟨nz, hz.2⟩) (mem D HD)
    exact ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true nd⟩, mem⟩

/-- A finite closed cover valid away from the origin also covers the
closure there. The separating product has an extra coordinate factor
so that it vanishes at the origin even for an empty list of pieces. -/
theorem projective_closure_cover (S : Set (Vec k n)) {ι : Type*} [Fintype ι]
    (P : ι → Ideal (Poly k n))
    (covers : ∀ z ∈ S, z ≠ 0 → ∃ i, z ∈ zeroLocus k (P i))
    {x : Vec k n} (hx : x ∈ zeroLocus k (vanishingIdeal k S)) (nx : x ≠ 0) :
    ∃ i, x ∈ zeroLocus k (P i) := by
  classical
  by_contra! outside
  have sep (i : ι) : ∃ f ∈ P i, eval x f ≠ 0 := by
    by_contra! all
    exact outside i (fun f hf ↦ all f hf)
  choose f mem ne using sep
  obtain ⟨j, nj⟩ := Function.ne_iff.mp nx
  have van : X j * (∏ i, f i) ∈ vanishingIdeal k S := by
    intro z hz
    change eval z (X j * ∏ i, f i) = 0
    rcases eq_or_ne z 0 with rfl | nz
    · simp
    obtain ⟨i, hi⟩ := covers _ hz nz
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i)
      (show eval z (f i) = 0 from hi _ (mem i)), mul_zero]
  have eq : eval x (X j * ∏ i, f i) = 0 := hx _ van
  rw [map_mul, eval_X, map_prod] at eq
  exact (mul_ne_zero nj (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ne i)) eq

/-- For a constructible cone with a single nonzero pivot away from its
vertex, its projective closure has a cover of total degree at most
`b*(b+1)^b`. Every piece meets the same pivot chart. -/
theorem constructibleCone_chartDegree [IsAlgClosed k] {N b : ℕ} (S : Set (Vec k (N+1)))
    (cb : complexity S b) (h : Fin (N+1)) (pivot : ∀ z ∈ S, z ≠ 0 → z h ≠ 0)
    (scale : ∀ a : k, ∀ z ∈ S, a • z ∈ S) :
    ∃ l : List (Ideal (Poly k (N+1)) × ℕ × ℕ), (l.map (fun t ↦ t.2.2)).sum ≤ b*(b+1)^b ∧
      (∀ t ∈ l, vanishingIdeal k S ≤ t.1 ∧ IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧
        DimDegree t.1 t.2.1 t.2.2 ∧ X h ∉ t.1) ∧
      ∀ z : Vec k (N+1), z ≠ 0 → (z ∈ zeroLocus k (vanishingIdeal k S) ↔
        ∃ t ∈ l, z ∈ zeroLocus k t.1) := by
  classical
  obtain ⟨_, parts, len, bounded, union⟩ := cb
  let good (t : Ideal (Poly k (N+1)) × ℕ × ℕ) := vanishingIdeal k S ≤ t.1 ∧
    IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2 ∧ X h ∉ t.1
  have combine (s : List (Chart k (N+1))) (hs : ∀ U ∈ s, U ∈ parts) :
      ∃ l : List (Ideal (Poly k (N+1)) × ℕ × ℕ), (l.map (fun t ↦ t.2.2)).sum ≤ s.length*(b+1)^b ∧
        (∀ t ∈ l, good t) ∧ ∀ z : Vec k (N+1), z h ≠ 0 → (∃ U ∈ s, (z h)⁻¹ • z ∈ U.carrier) →
          ∃ t ∈ l, z ∈ zeroLocus k t.1 := by
    induction s with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons U s ih =>
      have mem := hs U List.mem_cons_self
      obtain ⟨l, total, props, covers⟩ := chart_degreePieces U (bounded U mem) h S (by
        intro z nz hz
        have norm : (z h)⁻¹ • z ∈ S := union ▸ ⟨U, mem, hz⟩
        simpa [smul_smul, nz] using scale (z h) _ norm)
      obtain ⟨m, total', props', covers'⟩ := ih (fun V hV ↦ hs V (List.mem_cons_of_mem _ hV))
      refine ⟨l++m, ?_, fun t ht ↦ (List.mem_append.mp ht).elim (props t) (props' t), ?_⟩
      · rw [List.map_append, List.sum_append, List.length_cons, Nat.succ_mul, Nat.add_comm (s.length*_)]
        exact Nat.add_le_add total total'
      · rintro z nz ⟨V, hV, hz⟩
        rcases List.mem_cons.mp hV with rfl | hV
        · obtain ⟨t, ht, mem⟩ := covers _ nz hz
          exact ⟨t, List.mem_append_left _ ht, mem⟩
        · obtain ⟨t, ht, mem⟩ := covers' _ nz ⟨_, hV, hz⟩
          exact ⟨t, List.mem_append_right _ ht, mem⟩
  obtain ⟨l, total, props, covers⟩ := combine parts (fun _ hU ↦ hU)
  refine ⟨l, total.trans (Nat.mul_le_mul_right _ len), props, fun z nz ↦ ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨i, hi⟩ := projective_closure_cover S (fun i : Fin l.length ↦ (l.get i).1) (by
      intro x hx nx
      have scaled := scale (x h)⁻¹ x hx
      rw [union] at scaled
      obtain ⟨t, ht, mt⟩ := covers x (pivot x hx nx) scaled
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨i, mt⟩) hz nz
    exact ⟨_, l.get_mem i, hi⟩
  · rintro ⟨t, ht, hz⟩
    exact zeroLocus_anti_mono (props t ht).1 hz

end DimensionGrowth
