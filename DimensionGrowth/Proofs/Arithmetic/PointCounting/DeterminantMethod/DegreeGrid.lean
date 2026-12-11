/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents

/-! Grid counts uniform in the embedded degree. A fixed nonzero chart
coordinate permits homogeneous linear cuts throughout the induction. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem cardinal_le_cover_sum {α β : Type*} (T : Finset α) (l : List β)
    (parts : β → Finset α) (cost : β → ℕ)
    (cover : ∀ x ∈ T, ∃ b ∈ l, x ∈ parts b) (bound : ∀ b ∈ l, (parts b).card ≤ cost b) :
    T.card ≤ (l.map cost).sum := by
  classical
  have sub : T ⊆ Finset.univ.biUnion (fun i : Fin l.length ↦ parts (l.get i)) := by
    intro x hx
    obtain ⟨b,hb,mem⟩ := cover x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩
  calc
    _ ≤ _ := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    _ ≤ ∑ i : Fin l.length, cost (l.get i) :=
      Finset.sum_le_sum fun i _ ↦ bound _ (List.get_mem _ _)
    _ = _ := by rw [← List.sum_ofFn]; exact congrArg List.sum (l.ofFn_getElem_eq_map cost)

/-- On the chart xⱼ=a≠0 a grid of side L on an integral projective
d-fold of degree δ has at most δ L^d points, over any field. -/
theorem chartGrid_degree_bound {k : Type*} [Field k] {n d δ L : ℕ}
    (I : Ideal (Poly k n)) (hI : IsProjectiveIdeal I) (degree : DimDegree I d δ) (hδ : 0 < δ)
    (T : Finset (Vec k n)) (G : Fin n → Finset k) (hL : 1 ≤ L) (hG : ∀ i, (G i).card ≤ L)
    (grid : ∀ x ∈ T, ∀ i, x i ∈ G i) (onI : ∀ x ∈ T, x ∈ zeroLocus k I)
    (j : Fin n) (a : k) (ha : a ≠ 0) (chart : ∀ x ∈ T, x j = a) : T.card ≤ δ * L^d := by
  classical
  induction d using Nat.strong_induction_on generalizing δ I T with
  | ind d ih =>
    by_cases small : T.card ≤ 1
    · exact small.trans (one_le_mul_of_one_le_of_one_le hδ (one_le_pow₀ hL))
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by by_contra! h; exact ne (funext h)
    let F (b : k) : Poly k n := C a * X i - C b * X j
    have hf (b) : (F b).IsHomogeneous 1 := ((isHomogeneous_X k i).C_mul a).sub ((isHomogeneous_X k j).C_mul b)
    have van (z) (hz : z ∈ T) (b : k) : eval z (F b) = 0 ↔ z i = b := by
      simp [F,chart z hz,sub_eq_zero, mul_comm b a, ha]
    have nf (b : k) : F b ∉ I := fun h ↦ hi (((van x hx b).mp (onI _ hx _ h)).trans
      ((van y hy b).mp (onI _ hy _ h)).symm)
    choose pieces budget properties covering using fun b ↦
      properSection_components I hI degree (hf b) (nf b) (by decide)
    have useCover (z) (hz : z ∈ T) (b : k) (hb : z i = b) :
        ∃ p ∈ pieces b, z ∈ zeroLocus k p.1 := by
      have nz : z ≠ 0 := fun h ↦ ha ((chart z hz).symm.trans (congrFun h j))
      apply (covering b z nz).mp
      have below : I ⊔ Ideal.span {F b} ≤ vanishingIdeal k {z} := sup_le
        (fun g hg ↦ (mem_vanishingIdeal_singleton_iff z g).mpr (onI _ hz g hg))
        ((Ideal.span_singleton_le_iff_mem _).mpr ((mem_vanishingIdeal_singleton_iff z _).mpr ((van _ hz _).mpr hb)))
      exact fun g hg ↦ (mem_vanishingIdeal_singleton_iff z g).mp (below hg)
    obtain ⟨p,hp,_⟩ := useCover x hx (x i) rfl
    have dpos : 0 < d := by have := (properties _ p hp).2.2.1; omega
    let fibre (b : k) := T.filter (fun z ↦ z i = b)
    have fibreBound (b : k) : (fibre b).card ≤ δ * L^(d-1) := by
      let part (u : Ideal (Poly k n) × ℕ × ℕ) := (fibre b).filter (· ∈ zeroLocus k u.1)
      have sum := cardinal_le_cover_sum (fibre b) (pieces b) part (fun u ↦ u.2.2 * L^(d-1)) (by
        intro z hz
        obtain ⟨u,hu,zu⟩ := useCover z (Finset.mem_filter.mp hz).1 b (Finset.mem_filter.mp hz).2
        exact ⟨u,hu,Finset.mem_filter.mpr ⟨hz,zu⟩⟩) (by
        intro u hu
        obtain ⟨_,prime,dim,pos,deg⟩ := properties b u hu
        have mem (z) (hz : z ∈ part u) : z ∈ T :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
        have hpart := ih u.2.1 (by omega) u.1 prime deg pos (part u)
          (fun z hz ↦ grid z (mem _ hz)) (fun _ hz ↦ (Finset.mem_filter.mp hz).2)
          (fun z hz ↦ chart z (mem _ hz))
        rwa [show u.2.1 = d-1 by omega] at hpart)
      rw [List.sum_map_mul_right] at sum
      exact sum.trans (Nat.mul_le_mul_right _ (by simpa using budget b))
    calc
      T.card = ∑ b ∈ G i, (fibre b).card := Finset.card_eq_sum_card_fiberwise (fun z hz ↦ grid z hz i)
      _ ≤ ∑ _b ∈ G i, δ * L^(d-1) := Finset.sum_le_sum fun b _ ↦ fibreBound b
      _ ≤ L * (δ * L^(d-1)) := by simpa using Nat.mul_le_mul_right (δ * L^(d-1)) (hG i)
      _ = δ * L^d := by rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel dpos]

/-- Omitting the vertex, a projective cone on a coordinate grid has at
most n δ L^(d+1) representatives in the original n coordinates. -/
theorem coneGrid_degree_bound {k : Type*} [Field k] {n d δ L : ℕ}
    (I : Ideal (Poly k n)) (hI : IsProjectiveIdeal I) (degree : DimDegree I d δ) (hδ : 0 < δ)
    (T : Finset (Vec k n)) (G : Fin n → Finset k) (hL : 1 ≤ L) (hG : ∀ i, (G i).card ≤ L)
    (grid : ∀ x ∈ T, ∀ i, x i ∈ G i) (onI : ∀ x ∈ T, x ∈ zeroLocus k I)
    (nonzero : ∀ x ∈ T, x ≠ 0) : T.card ≤ n * δ * L^(d+1) := by
  classical
  let chart (j : Fin n) := T.filter (fun z ↦ z j ≠ 0)
  have cover : T ⊆ Finset.univ.biUnion chart := by
    intro z hz
    obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by by_contra! h; exact nonzero z hz (funext h)
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hz,hj⟩⟩
  have bound (j) : (chart j).card ≤ δ * L^(d+1) := by
    let vals := (G j).erase 0
    let fibre (a : k) := (chart j).filter (fun x ↦ x j = a)
    have sum : (chart j).card = ∑ a ∈ vals, (fibre a).card :=
      Finset.card_eq_sum_card_fiberwise fun z hz ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hz).2,grid z (Finset.mem_filter.mp hz).1 j⟩
    rw [sum]
    calc
      _ ≤ ∑ _a ∈ vals, δ * L^d := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have mem (z) (hz : z ∈ fibre a) : z ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
        exact chartGrid_degree_bound I hI degree hδ _ G hL hG (fun z hz ↦ grid z (mem _ hz))
          (fun z hz ↦ onI z (mem _ hz)) j a (Finset.mem_erase.mp ha).1 (fun _ hz ↦ (Finset.mem_filter.mp hz).2)
      _ ≤ L * (δ * L^d) := by simpa using Nat.mul_le_mul_right (δ * L^d) ((Finset.card_le_card
        (Finset.erase_subset 0 (G j))).trans (hG j))
      _ = _ := by rw [mul_left_comm, ← pow_succ']
  calc
    _ ≤ _ := (Finset.card_le_card cover).trans Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin n, δ * L^(d+1) := Finset.sum_le_sum fun j _ ↦ bound j
    _ = _ := by simp [Nat.mul_assoc]

end DimensionGrowth
