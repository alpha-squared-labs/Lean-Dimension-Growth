/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz

/-! Hyperplanes contained in a nonzero quadric. A defining linear
form divides the equation by the Nullstellensatz. Removing one such
factor leaves degree at most one, and therefore at most one further
hyperplane, also for a double hyperplane. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}

/-- Over an algebraically closed field, a polynomial vanishing on a
linear hyperplane is divisible by its linear equation. -/
theorem hyperplaneFactor (U : Submodule k (Vec k (n+1))) (dim : finrank k U = n)
    (P : Poly k (n+1)) (van : ∀ x ∈ U, eval x P = 0) :
    ∃ L : Poly k (n+1), L.totalDegree = 1 ∧ Prime L ∧ L ∣ P ∧ (U : Set _) = {x | eval x L = 0} := by
  have proper : U ≠ ⊤ := by
    intro eq
    rw [eq, finrank_top, finrank_fin_fun] at dim
    omega
  obtain ⟨f, nf, sub⟩ := U.exists_le_ker_of_lt_top proper.lt_top
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  rw [finrank_fin_fun] at rank
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  let L := functionalPolynomial f
  have ev (x) : eval x L = f x := eval_functionalPolynomial f x
  have nl : L ≠ 0 := by
    intro hz
    apply nf
    apply LinearMap.ext
    intro x
    change f x = 0
    rw [← ev, hz, map_zero]
  have one := (functionalPolynomial_hom f).totalDegree nl
  have prime : Prime L := (irreducible_of_totalDegree_eq_one one (by
    intro a h
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    exact nl (MvPolynomial.ext L 0 fun d ↦ by simpa using h d))).prime
  have locus : (U : Set _) = {x | eval x L = 0} := by
    ext x
    rw [eq]
    change f x = 0 ↔ eval x L = 0
    rw [ev]
  let I := Ideal.span {L}
  have pr : I.IsPrime := (Ideal.span_singleton_prime nl).mpr prime
  have hZ : zeroLocus k I = (U : Set _) := by
    rw [locus, show I = Ideal.span {L} from rfl, zeroLocus_span]
    ext x
    simp [MvPolynomial.aeval_eq_eval]
  have mem : P ∈ vanishingIdeal k (zeroLocus k I) := by
    rw [hZ]; exact van
  rw [vanishingIdeal_zeroLocus_eq_radical, pr.radical] at mem
  exact ⟨L, one, prime, Ideal.mem_span_singleton.mp mem, locus⟩

omit [IsAlgClosed k] in
private theorem equalLinearZeroSets {L G : Poly k n} (one : L.totalDegree = 1) (nl : L ≠ 0)
    (ng : G ≠ 0) (small : G.totalDegree ≤ 1) (dv : L ∣ G) :
    {x | eval x L = 0} = {x | eval x G = 0} := by
  obtain ⟨H, rfl⟩ := dv
  have nh := right_ne_zero_of_mul ng
  rw [totalDegree_mul_of_isDomain nl nh, one] at small
  obtain ⟨a, ha⟩ : ∃ a : k, H = C a :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  have na : a ≠ 0 := by rintro rfl; exact nh (ha.trans C_0)
  ext x
  simp [ha, na]

/-- Two fixed zero sets cover all possible vector hyperplanes in the
quadric. The empty case and repeated factors are allowed. -/
theorem quadricHyperplane_alternatives {Q : Poly k (n+1)} (nz : Q ≠ 0) (degree : Q.totalDegree ≤ 2) :
    ∃ S T : Set (Vec k (n+1)), ∀ U : Submodule k (Vec k (n+1)), finrank k U = n →
      (∀ x ∈ U, eval x Q = 0) → (U : Set _) = S ∨ (U : Set _) = T := by
  classical
  by_cases existsH : ∃ U : Submodule k (Vec k (n+1)), finrank k U = n ∧ ∀ x ∈ U, eval x Q = 0
  · obtain ⟨U, dim, van⟩ := existsH
    obtain ⟨L, one, pr, ⟨G, fac⟩, _⟩ := hyperplaneFactor U dim Q van
    rw [fac] at nz degree
    have ng := right_ne_zero_of_mul nz
    rw [totalDegree_mul_of_isDomain pr.ne_zero ng, one] at degree
    refine ⟨{x | eval x L = 0}, {x | eval x G = 0}, ?_⟩
    intro V vdim vvan
    obtain ⟨M, deg, pm, dv, locus⟩ := hyperplaneFactor V vdim Q vvan
    rw [fac] at dv
    exact ((pm.dvd_or_dvd dv).imp (fun h ↦ locus.trans (equalLinearZeroSets deg pm.ne_zero pr.ne_zero one.le h))
      (fun h ↦ locus.trans (equalLinearZeroSets deg pm.ne_zero ng (by omega) h)))
  · exact ⟨∅, ∅, fun U dim van ↦ (existsH ⟨U, dim, van⟩).elim⟩

end DimensionGrowth
