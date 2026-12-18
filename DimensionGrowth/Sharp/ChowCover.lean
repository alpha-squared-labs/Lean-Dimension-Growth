/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PrimePiece
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}

theorem trimmedBound (S : Set (Vec k n)) (l : List (Piece k n)) :
    ((l.filter (fun t ↦ GoodPiece S t)).map (fun t ↦ t.2.2)).sum ≤
      (l.map (fun t ↦ t.2.2)).sum := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    by_cases g : GoodPiece S t
    · simpa [g] using Nat.add_le_add_left ih t.2.2
    · simpa [g] using ih.trans (Nat.le_add_left _ t.2.2)

theorem trimmedCover (S : Set (Vec k (r+1))) {b : ℕ} (c : complexity S b)
    (dim : dimAtMost S (2:ℕ)) (j : Fin (r+1)) (piv : ∀ u ∈ S, u ≠ 0 → u j ≠ 0)
    (scale : ∀ a : k, ∀ u ∈ S, a • u ∈ S) :
    ∃ l : List (Piece k (r+1)), (l.map (fun t ↦ t.2.2)).sum ≤ b*(b+1)^b ∧
      (∀ t ∈ l, GoodPiece S t) ∧ ∀ u ∈ S, u ≠ 0 → ∃ t ∈ l, u ∈ zeroLocus k t.1 := by
  obtain ⟨l,total,props,cover⟩ := constructibleCone_chartDegree S c j piv scale
  have get (u) (hu : u ∈ S) (nz : u ≠ 0) : ∃ t ∈ l, u ∈ zeroLocus k t.1 :=
    (cover u nz).mp (fun _ hf ↦ hf u hu)
  have limit (t) (ht : t ∈ l) : t.2.1 ≤ 1 := by
    obtain ⟨lo,pr,_,dg,_⟩ := props t ht
    have b := (dimBelow pr dg lo).trans (affineDim_le_of_dimAtMost dim)
    have : t.2.1 + 1 ≤ 2 := by exact_mod_cast b
    omega
  refine ⟨l.filter (fun t ↦ GoodPiece S t),(trimmedBound S l).trans total,
    fun t ht ↦ of_decide_eq_true (List.mem_filter.mp ht).2,?_⟩
  intro u hu nz
  obtain ⟨t,ht,on⟩ := get u hu nz
  obtain ⟨lo,pr,pos,dg,p⟩ := props t ht
  rcases (limit t ht).eq_or_lt with one | small
  · obtain ⟨i,le⟩ := primePiece pr.2.1 lo p
      (fun i : Fin l.length ↦ zeroLocus k (l.get i).1) (by
        intro z hz v
        obtain ⟨a,ha,mem⟩ := get z hz (by rintro rfl; simp at v)
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
        exact ⟨i,mem⟩)
    obtain ⟨_,pr',pos',dg',_⟩ := props _ (l.get_mem i)
    have thick := dimBelow pr dg le
    rw [one] at thick
    refine ⟨_,List.mem_filter.mpr ⟨l.get_mem i,decide_eq_true ⟨pr',pos',dg',?_⟩⟩,?_⟩
    · rcases (limit _ (l.get_mem i)).eq_or_lt with a|a
      · exact Or.inr ⟨a,by simpa using thick⟩
      exact Or.inl (by omega)
    exact fun f hf ↦ on f (le (show f ∈ vanishingIdeal k (S ∩ zeroLocus k (l.get i).1) from
      fun _ h ↦ h.2 f hf))
  exact ⟨t,List.mem_filter.mpr ⟨ht,decide_eq_true ⟨pr,pos,dg,Or.inl (by omega)⟩⟩,on⟩

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpChowCover : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {r : ℕ}
    (e : Fin (r+1) ≃ ConicTestGrid), ∃ M : ℕ, ∀ {F P : Poly k 4},
    F.IsHomogeneous 4 → F ≠ 0 → Sparse F P → ∀ j,
    ∃ l : List (Piece k (r+1)), (l.map (fun t ↦ t.2.2)).sum ≤ M ∧
      (∀ t ∈ l, GoodPiece (params F P e j) t) ∧
      ∀ u ∈ params F P e j, u ≠ 0 → ∃ t ∈ l, u ∈ zeroLocus k t.1

theorem Result.sharpChowCover : Claim.sharpChowCover := by
  intro k _ _ _ r e
  obtain ⟨b,h⟩ := Result.sharpChowDimension (k:=k) e
  refine ⟨b*(b+1)^b,?_⟩
  intro F P hom nz sp j
  obtain ⟨c,d,t⟩ := h hom nz sp j
  exact trimmedCover _ c d j (fun _ hu ne ↦ (hu.resolve_left ne).1) t

end DimensionGrowth
