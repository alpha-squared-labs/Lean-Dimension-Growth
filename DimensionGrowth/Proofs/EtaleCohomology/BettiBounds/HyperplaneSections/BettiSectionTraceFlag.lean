/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffinePhaseTraces
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateCharacters
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-! The trace formula supplies the section Euler characteristics in Katz's
sigma–chi argument. The ranks in a row are indexed in complementary
degree, so a weak Lefschetz injection on the ordinary dual gives a
surjection from a lower section onto the preceding row. -/
@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

/-- Finite-dimensional Frobenius spaces in complementary degrees. -/
structure SectionFrobeniusRow (K : Type) [Field K] where
  group : ℕ → ModuleCat.{1} K
  finite (i : ℕ) : FiniteDimensional K (group i)
  frobenius (i : ℕ) : group i ≃ₗ[K] group i

namespace SectionFrobeniusRow
variable {K : Type} [Field K] (R : SectionFrobeniusRow K)

def rank (i : ℕ) := Module.finrank K (R.group i)

def trace (ι : K →+* ℂ) (d n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (d+1), (-1:ℂ)^i * ι (LinearMap.trace K (R.group i) ((R.frobenius i).toLinearMap^n))

theorem euler_le_of_trace (ι : K →+* ℂ) (d B : ℕ) (S : ℕ → ℂ) (bound : PhaseEulerDegreeBound S B)
    (formula : ∀ n : ℕ, R.trace ι d (n+1) = S (n+1)) :
    (sectionEuler R.rank d).natAbs ≤ B := by
  let := R.finite
  obtain ⟨P,Q,rat,deg⟩ := bound
  have eq := sectionEuler_eq_neg_lFunctionDegree ι (fun i ↦ ↥(R.group i)) R.frobenius d P Q rat.1 rat.2.1
    (fun n ↦ (formula n).trans (rat.trace n))
  have nz (T : ℂ[X]) (h : T.coeff 0 = 1) : algebraMap ℂ[X] (RatFunc ℂ) T ≠ 0 := by
    intro zero
    have b : T = 0 := IsFractionRing.injective ℂ[X] (RatFunc ℂ) (zero.trans (map_zero _).symm)
    simp [b] at h
  change (sectionEuler (fun i ↦ Module.finrank K (R.group i)) d).natAbs ≤ B
  rwa [eq,RatFunc.intDegree_div (nz P rat.1) (nz Q rat.2.1),RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial,Int.natAbs_neg]

end SectionFrobeniusRow

private theorem sum_compact_degrees (N : ℕ) (compact : ℤ → ℕ) (ordinary : ℕ → ℕ)
    (amplitude : ∀ q : ℤ, q < N ∨ 2*(N:ℤ) < q → compact q = 0)
    (dual : ∀ i ≤ N, compact (2*(N:ℤ)-i) = ordinary i) (ds : Finset ℤ) :
    ∑ q ∈ ds, compact q ≤ ∑ i ∈ Finset.range (N+1), ordinary i := by
  let s := ds.filter (fun q ↦ compact q ≠ 0)
  let j (q : ℤ) := (2*(N:ℤ)-q).toNat
  have mem (q : ℤ) (hq : q ∈ s) : (N:ℤ) ≤ q ∧ q ≤ 2*(N:ℤ) := by
    have nz := (Finset.mem_filter.mp hq).2
    constructor <;> by_contra! bad
    · exact nz (amplitude _ (.inl bad))
    · exact nz (amplitude _ (.inr bad))
  rw [← Finset.sum_filter_ne_zero (f := compact) ds]
  apply Finset.sum_le_sum_of_injOn j
  · intro a ha b hb eq
    have := mem a ha
    have := mem b hb
    dsimp [j] at eq
    omega
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    have := mem q hq
    simp only [Finset.mem_range,j]
    omega
  · intro q hq
    have := mem q hq
    have e : 2*(N:ℤ) - (j q:ℤ) = q := by dsimp [j]; omega
    exact (e ▸ dual (j q) (by dsimp [j]; omega)).le
  · exact fun _ _ _ ↦ Nat.zero_le _

/-- Geometric inputs on a flag. The last geometric section is a connected
curve with a rank-one sheaf. Only finite extension traces are requested,
and the lower-dimensional compact rows use their own Frobenius actions. -/
structure SectionTraceFlag {k : Type} [Field k] [Fintype k] (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)]
    {K : Type} [Field K] (ι : K →+* ℂ) (N D : ℕ) (signed : Bool) (compact : ℤ → ℕ) where
  row : ℕ → SectionFrobeniusRow K
  amplitude (q : ℤ) : q < N ∨ 2*(N:ℤ) < q → compact q = 0
  top (i : ℕ) : i ≤ N → compact (2*(N:ℤ)-i) = (row N).rank i
  curve : (row 1).rank 0 ≤ 1
  restriction (d : ℕ) : 0 < d → d < N → ∀ i ≤ d,
    ∃ g : (row d).group i →ₗ[K] (row (d+1)).group i, Function.Surjective g
  sectionTrace (d : ℕ) : 0 < d → d ≤ N →
    ∃ (M : IntermediateField L (Alg k)) (_ : FiniteDimensional L M) (_ : Fintype M),
    ∃ (f : Poly M d) (u : Option (Fin d)), f.totalDegree ≤ D ∧ u.isSome = signed ∧
      ∀ n : ℕ, (row d).trace ι d (n+1) =
        affineExtensionTrace (extendChar (E := M) (extendChar (E := L) ψ)) f u (n+1)

theorem sectionCompactSum_of_eulerBounds (N B : ℕ) (r : ℕ → ℕ → ℕ) (compact : ℤ → ℕ)
    (base : 2 ≤ B) (pos : 0 < N)
    (amplitude : ∀ q : ℤ, q < N ∨ 2*(N:ℤ) < q → compact q = 0)
    (top : ∀ i ≤ N, compact (2*(N:ℤ)-i) = r N i)
    (curve : r 1 0 ≤ 1)
    (resStep : ∀ d, 0 < d → d < N → ∀ i ≤ d, r (d+1) i ≤ r d i)
    (bounds : ∀ d, 0 < d → d ≤ N → (sectionEuler (r d) d).natAbs ≤ B^d) (ds : Finset ℤ) :
    ∑ q ∈ ds, compact q ≤ 3*B^N := by
  let h (d i : ℕ) := if d = 0 then 1 else r d i
  have res (d : ℕ) (lt : d < N) (i : ℕ) (le : i ≤ d) : h (d+1) i ≤ h d i := by
    cases d with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero le
      exact curve
    | succ d =>
      exact resStep (d+1) (Nat.zero_lt_succ _) lt i le
  have euler (d : ℕ) (le : d ≤ N) : (sectionEuler (h d) d).natAbs ≤ B^d := by
    by_cases z : d = 0
    · subst d
      simp [sectionEuler,h]
    simpa only [h,ite_eq_right z] using bounds d (Nat.pos_of_ne_zero z) le
  have total := sectionBetti_of_eulerPowers h N _ base res euler
  have eq : h N = r N := by simp [h,pos.ne']
  exact (sum_compact_degrees N compact _ amplitude top ds).trans (eq ▸ total)

theorem SectionTraceFlag.bound_of_eulerBounds {k : Type} [Field k] [Fintype k] {ψ : AddChar k ℂ}
    {L : Type} [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] {K : Type} [Field K]
    {ι : K →+* ℂ} {N D : ℕ} {signed : Bool} {compact : ℤ → ℕ}
    (A : SectionTraceFlag ψ L ι N D signed compact)
    (B : ℕ) (base : 2 ≤ B) (pos : 0 < N)
    (bounds : ∀ d, 0 < d → d ≤ N → (sectionEuler (A.row d).rank d).natAbs ≤ B^d) (ds : Finset ℤ) :
    ∑ q ∈ ds, compact q ≤ 3*B^N := by
  apply sectionCompactSum_of_eulerBounds N B (fun d ↦ (A.row d).rank) compact base pos A.amplitude A.top A.curve _ bounds ds
  intro d dp lt i le
  obtain ⟨g,onto⟩ := A.restriction d dp lt i le
  have := (A.row d).finite i
  exact LinearMap.finrank_le_finrank_of_surjective onto

theorem SectionTraceFlag.bound {k : Type} [Field k] [Fintype k] {ψ : AddChar k ℂ}
    {L : Type} [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] {K : Type} [Field K]
    {ι : K →+* ℂ} {N D : ℕ} {signed : Bool} {compact : ℤ → ℕ}
    (A : SectionTraceFlag ψ L ι N D signed compact)
    (higher : ∀ d, 2 ≤ d → d ≤ N → HigherAffineEulerDegrees d) (pos : 0 < N)
    (degreePos : 0 < D) (large : D < ringChar k) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (ds : Finset ℤ) :
    ∑ q ∈ ds, compact q ≤ 3*(sectionDegreeBase D signed)^N := by
  have base : 2 ≤ sectionDegreeBase D signed := by cases signed <;> simp [sectionDegreeBase]; omega
  apply A.bound_of_eulerBounds _ base pos _ ds
  intro d dp le
  obtain ⟨M,fd,ft,f,u,degree,hs,trace⟩ := A.sectionTrace d dp le
  have char : ringChar M = ringChar k := (Algebra.ringChar_eq L M).symm.trans (Algebra.ringChar_eq k L).symm
  have ntM := descendedTraceCharacter_nontrivial (L := M) _ (descendedTraceCharacter_nontrivial (L := L) ψ nt)
  have b := affineSection_eulerDegree (fun hd ↦ higher d hd le) _ ntM (char ▸ odd)
    dp D (char ▸ large) f u degree
  simpa only [hs] using (A.row d).euler_le_of_trace ι d _ _ b trace

/-- For curves the extension sums give the bound using only the geometric flag. -/
theorem SectionTraceFlag.curve_bound {k : Type} [Field k] [Fintype k] {ψ : AddChar k ℂ}
    {L : Type} [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] {K : Type} [Field K]
    {ι : K →+* ℂ} {D : ℕ} {signed : Bool} {compact : ℤ → ℕ}
    (A : SectionTraceFlag ψ L ι 1 D signed compact)
    (degreePos : 0 < D) (large : D < ringChar k) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (ds : Finset ℤ) :
    ∑ q ∈ ds, compact q ≤ 3*sectionDegreeBase D signed := by
  simpa only [pow_one] using A.bound (fun d _ _ ↦ by omega) Nat.one_pos degreePos large odd nt ds

end DimensionGrowth.BettiPhaseGraph
