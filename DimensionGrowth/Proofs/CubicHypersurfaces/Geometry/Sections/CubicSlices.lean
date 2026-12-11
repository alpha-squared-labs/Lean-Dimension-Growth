/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! Freezing complementary coordinates of a cubic after choosing its
smooth coordinate block in the count using smooth cubic slices. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

/-- Substitute constants for the last s variables, leaving the original
first m variables as polynomial variables. -/
def freezeTrailing {k : Type*} [Field k] {m s : ℕ} (z : Vec k s) :
    Poly k (m+s) →+* Poly k m :=
  eval₂Hom C (Fin.append X (fun i ↦ C (z i)))

theorem eval_freezeTrailing {k : Type*} [Field k] {m s : ℕ} (F : Poly k (m+s))
    (x : Vec k m) (z : Vec k s) : eval x (freezeTrailing z F) = eval (Fin.append x z) F := by
  exact DFunLike.congr_fun (show (eval x).comp (freezeTrailing z) = eval (Fin.append x z) by
    ext j
    · simp [freezeTrailing]
    · cases j using Fin.addCases <;> simp [freezeTrailing]) F

private theorem freeze_monomial {k : Type*} [Field k] {m s : ℕ} (z : Vec k s)
    (e : Fin (m+s) →₀ ℕ) (c : k) :
    freezeTrailing (m := m) z (monomial e c) =
      C (c * ∏ j, (z j)^(e (j.natAdd m))) * ∏ i, (X i : Poly k m)^(e (i.castAdd s)) := by
  change eval₂ C _ (monomial e c) = _
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, map_mul, map_prod, map_pow]
  ring

/-- In every parallel affine slice the top cubic is the restriction to
the linear space parallel to the slice. This includes slices on which
that restriction vanishes identically. -/
theorem cubicSlice_leading {k : Type*} [Field k] {m s : ℕ} (F : Poly k (m+s))
    (hf : F.IsHomogeneous 3) (z : Vec k s) :
    (freezeTrailing z F).totalDegree ≤ 3 ∧
      homogeneousComponent 3 (freezeTrailing z F) = freezeTrailing (0 : Vec k s) F := by
  classical
  let hdeg (e : Fin (m+s) →₀ ℕ) := ∑ i : Fin m, e (i.castAdd s)
  let tdeg (e : Fin (m+s) →₀ ℕ) := ∑ j : Fin s, e (j.natAdd m)
  have hsum (e) (he : e ∈ F.support) : hdeg e + tdeg e = 3 := by
    have hu := Finsupp.sum_fintype e (fun _ a ↦ a) (fun _ ↦ rfl)
    exact (Fin.sum_univ_add _).symm.trans (hu.symm.trans (hf.degree_eq_sum_deg_support he).symm)
  have hmono (e : Fin (m+s) →₀ ℕ) (c : k) :
      (freezeTrailing z (monomial e c)).IsHomogeneous (hdeg e) := by
    rw [freeze_monomial]
    exact (IsHomogeneous.prod _ _ _ (fun i _ ↦ isHomogeneous_X_pow (R := k) i _)).C_mul _
  have expand (y : Vec k s) : freezeTrailing y F =
      ∑ e ∈ F.support, freezeTrailing y (monomial e (F.coeff e)) := by
    simpa only [map_sum] using congrArg (freezeTrailing y) F.as_sum
  rw [expand z, expand 0, map_sum]
  constructor
  · exact totalDegree_finsetSum_le fun e he ↦ (hmono e _).totalDegree_le.trans
      ((Nat.le_add_right _ _).trans_eq (hsum e he))
  · apply Finset.sum_congr rfl
    intro e he
    have h := hsum e he
    by_cases ht : tdeg e = 0
    · have hz : ∀ j : Fin s, e (j.natAdd m) = 0 :=
        fun j ↦ Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun i _ ↦ Nat.zero_le (e (i.natAdd m)))
          (Finset.mem_univ j)).trans_eq ht)
      have hh : hdeg e = 3 := by omega
      rw [homogeneousComponent_eq_self (hh ▸ hmono e _)]
      simp [freeze_monomial, hz]
    · have hh : hdeg e < 3 := by omega
      rw [homogeneousComponent_eq_zero 3 _ ((hmono e _).totalDegree_le.trans_lt hh), freeze_monomial]
      obtain ⟨j, hj⟩ : ∃ j : Fin s, e (j.natAdd m) ≠ 0 := by
        by_contra! hz
        exact ht (Finset.sum_eq_zero fun j _ ↦ hz j)
      have hprod : (∏ j : Fin s, (0:k)^(e (j.natAdd m))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
      simp [hprod]

/-- If the cubic restriction in the smooth directions is nonzero then
every affine slice still has degree exactly three and the same form at
infinity after geometric base change. -/
theorem cubicSlice_atInfinity {k : Type*} [Field k] {m s : ℕ} (F : Poly k (m+s))
    (hf : F.IsHomogeneous 3) (h₀ : freezeTrailing (0 : Vec k s) F ≠ 0) (z : Vec k s) :
    (freezeTrailing z F).totalDegree = 3 ∧
      atInfinity (freezeTrailing z F) = geometric (freezeTrailing (0 : Vec k s) F) := by
  obtain ⟨hle, htop⟩ := cubicSlice_leading F hf z
  have heq : (freezeTrailing z F).totalDegree = 3 := hle.antisymm (le_of_not_gt fun h ↦
    h₀ (htop.symm.trans (homogeneousComponent_eq_zero 3 _ h)))
  exact ⟨heq, by rw [atInfinity, heq, htop]⟩

end DimensionGrowth
