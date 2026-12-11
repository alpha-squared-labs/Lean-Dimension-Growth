/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.FilteredEvaluation
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Degree filtration of an affine cubic in three variables, including the
complement to a tangent power used at each precision in the strong coefficient-height cutoff. -/

public noncomputable section
open MvPolynomial Module
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type*} [Field k]

private abbrev boundedPiece (n t : ℕ) (k : Type*) [Field k] := restrictTotalDegree (Fin n) k t

/-- Degree filtration of the affine coordinate ring of a hypersurface. -/
abbrev quotientPiece {n : ℕ} (g : Poly k n) (t : ℕ) :=
  LinearMap.range ((Ideal.Quotient.mkₐ k (Ideal.span {g})).toLinearMap.comp
    (restrictTotalDegree (Fin n) k t).subtype)

/-- The affine cubic has this many sections in total degree at most `t`. -/
@[expose] def cubicPieceRank (t : ℕ) : ℕ := 3*t*(t+1)/2+1

theorem cubicPieceRank_twice (t : ℕ) : 2*cubicPieceRank t = 3*t*(t+1)+2 := by
  have hd : 2 ∣ 3*t*(t+1) := by
    rw [Nat.mul_assoc]; exact dvd_mul_of_dvd_right t.two_dvd_mul_add_one _
  dsimp [cubicPieceRank]
  rw [Nat.mul_add, Nat.mul_div_cancel' hd]

theorem choose_cubicPieceRank (t : ℕ) :
    (t+3).choose 3 = t.choose 3 + cubicPieceRank t := by
  have hp (n : ℕ) : (n+1).choose 2 = n + n.choose 2 := by
    simpa using Nat.choose_succ_succ n 1
  have hc (n : ℕ) : (n+1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ n 2
  have hdiv : 2*((t+1).choose 2) = t*(t+1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (t+1) t,
      Nat.mul_div_cancel' t.two_dvd_mul_add_one]
  have he := cubicPieceRank_twice t
  have hmul : 3*t*(t+1) = 3*(t*(t+1)) := Nat.mul_assoc ..
  have := hc t
  have := hc (t+1)
  have := hc (t+2)
  have := hp t
  have := hp (t+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

private theorem bounded_mem {n t : ℕ} {f : Poly k n} :
    f ∈ boundedPiece n t k ↔ f.totalDegree ≤ t := mem_restrictTotalDegree ..

private theorem degree_multiplier {n t e : ℕ} {g p h : Poly k n} (hg : g.totalDegree = e)
    (hg0 : g ≠ 0) (heq : p = g*h) (hp : p.totalDegree ≤ t) : h.totalDegree ≤ t-e := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [heq, totalDegree_mul_of_isDomain hg0 hh, hg] at hp
    omega

theorem cubicFiltered_rank (g : Poly k 3) (hg : g.totalDegree = 3) (t : ℕ) :
    finrank k (quotientPiece g t) = cubicPieceRank t := by
  let I := Ideal.span {g}
  let π := (Ideal.Quotient.mkₐ k I).toLinearMap.comp (boundedPiece 3 t k).subtype
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg
  have hdim (a : ℕ) : finrank k (boundedPiece 3 a k) = (a+3).choose 3 := by
    simpa using TauCeti.finrank_restrictTotalDegree (Fin 3) k a
  have kerDim : finrank k (LinearMap.ker π) = t.choose 3 := by
    by_cases ht : 3 ≤ t
    · let μ : boundedPiece 3 (t-3) k →ₗ[k] boundedPiece 3 t k :=
        (((LinearMap.mulRight k g).comp (boundedPiece 3 (t-3) k).subtype).codRestrict _ fun p ↦ by
          change p.val*g ∈ boundedPiece 3 t k
          apply bounded_mem.mpr ((totalDegree_mul p.val g).trans ?_)
          have := bounded_mem.mp p.property
          omega)
      have hinj : Function.Injective μ := fun p q h ↦ Subtype.ext (mul_right_cancel₀ hg0
        (congrArg Subtype.val h))
      have he : LinearMap.ker π = LinearMap.range μ := by
        ext p
        constructor
        · intro hp
          obtain ⟨h, hmul⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
            (show Ideal.Quotient.mk I p.val = 0 from hp))
          exact ⟨⟨h, bounded_mem.mpr (degree_multiplier hg hg0 hmul (bounded_mem.mp p.property))⟩,
            Subtype.ext ((mul_comm h g).trans hmul.symm)⟩
        · rintro ⟨p, rfl⟩
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _)))
      rw [he, LinearMap.finrank_range_of_inj hinj, hdim, Nat.sub_add_cancel ht]
    · have he : LinearMap.ker π = ⊥ := by
        apply eq_bot_iff.mpr
        intro p hp
        have hm := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
          (show Ideal.Quotient.mk I p.val = 0 from hp))
        suffices p.val = 0 by exact Subtype.ext this
        by_contra hn
        have := (totalDegree_le_of_dvd_of_isDomain hm hn).trans (bounded_mem.mp p.property)
        omega
      rw [he, finrank_bot, Nat.choose_eq_zero_of_lt (by omega)]
  have hr := π.finrank_range_add_finrank_ker
  rw [kerDim, hdim, choose_cubicPieceRank] at hr
  change finrank k (LinearMap.range π) = _
  omega

/-- A basis of the complement to `L^w` has exactly the difference of the two
filtered cubic ranks. The multiplier of the cubic and that of the tangent
power are both chosen with the degree bounds needed for integral lifting. -/
theorem cubicTangent_complement (g L : Poly k 3) (hg : Irreducible g) (hd : g.totalDegree = 3)
    (hl : L.totalDegree ≤ 1) (hl0 : L ≠ 0) {t w : ℕ} (hw : w ≤ t) :
    ∃ (c : ℕ) (B : Fin c → Poly k 3), c+cubicPieceRank (t-w) = cubicPieceRank t ∧
      (∀ i, (B i).totalDegree ≤ t) ∧ ∀ f : Poly k 3, f.totalDegree ≤ t →
        ∃ (a : Fin c → k) (q h : Poly k 3), q.totalDegree ≤ t-w ∧ h.totalDegree ≤ t-3 ∧
          f = (∑ i, a i • B i) + L^w*q + g*h := by
  classical
  let I := Ideal.span {g}
  let π := Ideal.Quotient.mkₐ k I
  let : I.IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg.prime
  have hlq : π L ≠ 0 := by
    intro h
    have := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h)) hl0
    omega
  have hpow : (L^w).totalDegree ≤ w := (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left w hl)
  have hmul {p : Poly k 3} (hp : p.totalDegree ≤ t-w) : (L^w*p).totalDegree ≤ t :=
    (totalDegree_mul ..).trans (by omega)
  let F := quotientPiece g t
  let U := quotientPiece g (t-w)
  let μ : U →ₗ[k] F := (((LinearMap.mulLeft k (π (L^w))).comp U.subtype).codRestrict F fun z ↦ by
    obtain ⟨p, hp⟩ := z.property
    refine ⟨⟨L^w*p.val, bounded_mem.mpr (hmul (bounded_mem.mp p.property))⟩, ?_⟩
    change π (L^w * p.val) = π (L^w) * z.val
    rw [map_mul, show π p.val = z.val from hp])
  have hi : Function.Injective μ := fun y z h ↦
    Subtype.ext (mul_left_cancel₀ (show π (L^w) ≠ 0 by rw [map_pow]; exact pow_ne_zero _ hlq)
      (congrArg Subtype.val h))
  let W := LinearMap.range μ
  let c := finrank k (F ⧸ W)
  let β := finBasis k (F ⧸ W)
  choose v hv using fun i : Fin c ↦ W.mkQ_surjective (β i)
  choose B hB using fun i ↦ (v i).property
  refine ⟨c, fun i ↦ (B i).val, ?_, fun i ↦ bounded_mem.mp (B i).property, ?_⟩
  · have hr := W.finrank_quotient_add_finrank
    rw [show finrank k W = finrank k U from LinearMap.finrank_range_of_inj hi,
      cubicFiltered_rank g hd, cubicFiltered_rank g hd] at hr
    exact hr
  intro f hf
  let z : F := ⟨π f, ⟨⟨f, bounded_mem.mpr hf⟩, rfl⟩⟩
  let a (i : Fin c) := β.repr (W.mkQ z) i
  have hz : z - ∑ i, a i • v i ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (z - ∑ i, a i • v i) = 0
    simp only [map_sub, map_sum, map_smul, hv]
    exact sub_eq_zero.mpr (β.sum_repr _).symm
  obtain ⟨y, hy⟩ := hz
  obtain ⟨q, hq⟩ := y.property
  let sumB := ∑ i, a i • (B i).val
  have hsum : π sumB = ∑ i, a i • (v i).val := by
    simp only [sumB, map_sum, map_smul, show ∀ i, π (B i).val = (v i).val from hB]
  have he : π (f - sumB - L^w*q.val) = 0 := by
    have h := congrArg Subtype.val hy
    change π (L^w)*y.val = z.val - _ at h
    rw [map_sub, map_sub, map_mul, hsum, show π q.val = y.val from hq, h]
    simp [z]
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have hsumDeg : sumB.totalDegree ≤ t := bounded_mem.mp <|
    (boundedPiece 3 t k).sum_mem (fun i _ ↦ (boundedPiece 3 t k).smul_mem _ (B i).property)
  refine ⟨a, q.val, h, bounded_mem.mp q.property, degree_multiplier hd hg.ne_zero hh
    ((totalDegree_sub ..).trans (max_le ((totalDegree_sub ..).trans (max_le hf hsumDeg))
      (hmul (bounded_mem.mp q.property)))), ?_⟩
  change f = sumB + L^w*q.val + g*h
  linear_combination hh

end DimensionGrowth
