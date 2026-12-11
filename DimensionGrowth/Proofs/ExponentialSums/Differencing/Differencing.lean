/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Lattices

/-! Finite differencing on a congruence set. All shifts and correlations
are in the original additive group of integral vectors. -/

public noncomputable section
open scoped BigOperators Classical

namespace DimensionGrowth

private theorem finite_translation_bound {V : Type*} [AddCommGroup V] [DecidableEq V] (f : V →₀ ℝ)
    (H : Finset V) (hH : H.Nonempty) (A : Set V)
    (stable : ∀ u ∈ H, ∀ x, x+u ∈ A ↔ x ∈ A) :
    let E := ∑ x ∈ f.support, A.indicator (fun z ↦ f z) x
    let D := H.biUnion fun u ↦ H.image (fun v ↦ u-v)
    let occ := {x ∈ A | ∃ u ∈ H, x+u ∈ f.support}
    (H.card : ℝ) * |E|^2 ≤ occ.ncard * ∑ h ∈ D, |∑ x ∈ f.support, f (x+h)*f x| := by
  let T := H.biUnion fun u ↦ f.support.image (fun z ↦ z-u)
  let O := T.filter (· ∈ A)
  let D := H.biUnion fun u ↦ H.image (fun v ↦ u-v)
  let E := ∑ x ∈ f.support, A.indicator (fun z ↦ f z) x
  let F := fun x ↦ ∑ u ∈ H, f (x+u)
  let corr := fun h ↦ ∑ x ∈ f.support, f (x+h)*f x
  have hoc : {x ∈ A | ∃ u ∈ H, x+u ∈ f.support} = (O : Set V) := by
    ext x
    simp only [O, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hA, u, hu, hx⟩
      exact ⟨⟨u, hu, x+u, hx, add_sub_cancel_right ..⟩, hA⟩
    · rintro ⟨⟨u, hu, z, hz, rfl⟩, hA⟩
      exact ⟨hA, u, hu, by simpa using hz⟩
  have shift (u : V) (hu : u ∈ H) (g : V → ℝ) (hg : ∀ x ∉ f.support, g x = 0) :
      ∑ x ∈ T, g (x+u) = ∑ x ∈ f.support, g x := by
    let U := f.support.image fun z ↦ z-u
    have hUT : U ⊆ T := Finset.subset_biUnion_of_mem (fun u : V ↦ f.support.image (fun z ↦ z-u)) hu
    calc
      _ = ∑ x ∈ U, g (x+u) := (Finset.sum_subset hUT (fun x _ hx ↦ hg _ (fun h ↦
        hx (Finset.mem_image.mpr ⟨x+u, h, add_sub_cancel_right ..⟩)))).symm
      _ = _ := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ sub_left_inj.mp h)]
        simp
  have hfirst : ∑ x ∈ O, F x = (H.card : ℝ)*E := by
    rw [Finset.sum_comm]
    have horig (u : V) (hu : u ∈ H) : ∑ x ∈ O, f (x+u) = E := by
      calc
        _ = ∑ x ∈ T, A.indicator (fun z ↦ f z) (x+u) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x _
          simp only [Set.indicator_apply, stable u hu]
        _ = _ := shift u hu _ (fun x hx ↦ by
          simp [Set.indicator_apply, Finsupp.notMem_support_iff.mp hx])
    simpa [nsmul_eq_mul] using Finset.sum_congr rfl horig
  have hcorr (u v : V) (hv : v ∈ H) :
      ∑ x ∈ T, f (x+u)*f (x+v) = corr (u-v) := by
    have h := shift v hv (fun z ↦ f (z+(u-v))*f z)
      (fun z hz ↦ by simp [Finsupp.notMem_support_iff.mp hz])
    simpa only [show ∀ x : V, x+v+(u-v) = x+u by intro x; abel] using h
  have hsquare : ∑ x ∈ T, (F x)^2 = ∑ u ∈ H, ∑ v ∈ H, corr (u-v) := by
    simp only [F, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun v hv ↦ by simpa only [mul_comm] using hcorr u v hv)
  have hrow (u : V) (hu : u ∈ H) :
      ∑ v ∈ H, corr (u-v) ≤ ∑ h ∈ D, |corr h| := calc
    _ ≤ ∑ v ∈ H, |corr (u-v)| := Finset.sum_le_sum (fun _ _ ↦ le_abs_self _)
    _ = ∑ h ∈ H.image (fun v ↦ u-v), |corr h| :=
      (Finset.sum_image (s := H) (f := fun h ↦ |corr h|)
        (g := fun v ↦ u-v) (fun _ _ _ _ h ↦ sub_right_inj.mp h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_biUnion_of_mem (fun u : V ↦ H.image (fun v ↦ u-v)) hu)
      (fun _ _ _ ↦ abs_nonneg _)
  have htotal : ∑ x ∈ O, (F x)^2 ≤ (H.card : ℝ) * ∑ h ∈ D, |corr h| := calc
    _ ≤ ∑ x ∈ T, (F x)^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ sq_nonneg _)
    _ ≤ _ := by rw [hsquare]; simpa [nsmul_eq_mul] using Finset.sum_le_sum hrow
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq O (fun _ ↦ (1:ℝ)) F
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hfirst] at hCS
  have hp : 0 < (H.card : ℝ) := by exact_mod_cast hH.card_pos
  dsimp only
  rw [hoc, Set.ncard_coe_finset, sq_abs]
  change (H.card : ℝ)*E^2 ≤ O.card * ∑ h ∈ D, |corr h|
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hCS.trans (mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg O.card))]

/-- Translating by vectors in the prescribed ideal preserves the polynomial
congruence, so the finite translation inequality applies to the exact support. -/
theorem twoPrimeDifference : Claim.finiteTwoPrimeDifference := by
  intro K _ _ n P f H F hH hP
  refine finite_translation_bound f H hH {x | MvPolynomial.eval x F ∈ P} ?_
  intro u hu x
  let q := Ideal.Quotient.mk P
  have hq : q ∘ (x+u) = q ∘ x := by
    funext i
    simp [q, Function.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hP u hu i)]
  change MvPolynomial.eval (x+u) F ∈ P ↔ MvPolynomial.eval x F ∈ P
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  change q (MvPolynomial.eval (x+u) F) = 0 ↔ q (MvPolynomial.eval x F) = 0
  rw [MvPolynomial.eval₂_comp, MvPolynomial.eval₂_comp, hq]

end DimensionGrowth
