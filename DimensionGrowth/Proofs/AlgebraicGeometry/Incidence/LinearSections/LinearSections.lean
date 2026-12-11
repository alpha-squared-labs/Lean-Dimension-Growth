/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.FieldExtensions.Descent

/-! Linear sections of a possibly mixed-dimensional cover. Components
contained in a cutting hyperplane retain their original dimension and degree. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem prime_degreeCover {k : Type*} [Field k] {n d e : ℕ} (P : Ideal (Poly k n))
    (hp : IsProjectiveIdeal P) (degree : DimDegree P d e) (pos : 0 < e) :
    projectiveDegreeCover P e := by
  refine ⟨[(P,d,e)],by simp,?_,?_⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨le_rfl,hp,pos,degree⟩
  · simp

theorem mem_zeroLocus_principalSection {k : Type*} [Field k] {n : ℕ} (P : Ideal (Poly k n)) (F : Poly k n)
    (x : Vec k n) : x ∈ zeroLocus k (P ⊔ Ideal.span {F}) ↔ x ∈ zeroLocus k P ∧ eval x F = 0 := by
  constructor
  · intro h
    exact ⟨zeroLocus_anti_mono (show P ≤ P ⊔ Ideal.span {F} from le_sup_left) h,
      h _ ((show Ideal.span {F} ≤ P ⊔ Ideal.span {F} from le_sup_right) (Ideal.mem_span_singleton_self _))⟩
  · rintro ⟨hp,hf⟩ g hg
    have le : P ⊔ Ideal.span {F} ≤ vanishingIdeal k {x} := sup_le
      (fun p h ↦ (mem_vanishingIdeal_singleton_iff x p).mpr (hp _ h))
      ((Ideal.span_singleton_le_iff_mem _).mpr ((mem_vanishingIdeal_singleton_iff x F).mpr hf))
    exact (mem_vanishingIdeal_singleton_iff x g).mp (le hg)

private theorem prime_formSection {k : Type*} [Field k] {n d e r : ℕ} (P : Ideal (Poly k n))
    (hp : IsProjectiveIdeal P) (degree : DimDegree P d e) (pos : 0 < e) {F : Poly k n}
    (hom : F.IsHomogeneous r) (hr : 0 < r) : projectiveDegreeCover (P ⊔ Ideal.span {F}) (r*e) := by
  by_cases hf : F ∈ P
  · rw [sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hf)]
    obtain ⟨l,total,props,cov⟩ := prime_degreeCover P hp degree pos
    exact ⟨l, total.trans (Nat.le_mul_of_pos_left e hr), props, cov⟩
  · exact properSection_degreeCover P hp degree hom hf hr

/-- A positive-degree hypersurface multiplies the total reduced
degree budget by at most its degree, including improper intersections. -/
theorem projectiveDegreeCover.formSection {k : Type*} [Field k] {n M r : ℕ}
    {J : Ideal (Poly k n)} (h : projectiveDegreeCover J M) {F : Poly k n} (hf : F.IsHomogeneous r) (hr : 0 < r) :
    projectiveDegreeCover (J ⊔ Ideal.span {F}) (r*M) := by
  obtain ⟨l,total,props,cov⟩ := h
  let good (I : Ideal (Poly k n)) (t : Ideal (Poly k n) × ℕ × ℕ) :=
    I ≤ t.1 ∧ IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2
  have refineList (s : List (Ideal (Poly k n) × ℕ × ℕ)) (hs : ∀ t ∈ s, good J t) :
      ∃ u : List (Ideal (Poly k n) × ℕ × ℕ),
        (u.map (fun t ↦ t.2.2)).sum ≤ r*(s.map (fun t ↦ t.2.2)).sum ∧
        (∀ t ∈ u, good (J ⊔ Ideal.span {F}) t) ∧
        ∀ x : Vec k n, x ≠ 0 → ((∃ t ∈ s, x ∈ zeroLocus k t.1) ∧ eval x F = 0 ↔
          ∃ t ∈ u, x ∈ zeroLocus k t.1) := by
    induction s with
    | nil => exact ⟨[],by simp,by simp,by simp⟩
    | cons t s ih =>
      obtain ⟨below,hP,pos,deg⟩ := hs t List.mem_cons_self
      obtain ⟨v,hv,propV,covV⟩ := prime_formSection t.1 hP deg pos hf hr
      obtain ⟨w,hw,propW,covW⟩ := ih fun p hp ↦ hs p (List.mem_cons_of_mem _ hp)
      refine ⟨v++w,?_,?_,?_⟩
      · simpa only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.mul_add] using Nat.add_le_add hv hw
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨le,rest⟩ := propV p hp
          exact ⟨(sup_le_sup_right below _).trans le,rest⟩
        · exact propW p hp
      · intro x nx
        have a := covV x nx
        rw [mem_zeroLocus_principalSection] at a
        have b := covW x nx
        constructor
        · rintro ⟨⟨p,hp,mem⟩,zero⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · obtain ⟨q,hq,hx⟩ := a.mp ⟨mem,zero⟩
            exact ⟨q,List.mem_append_left _ hq,hx⟩
          · obtain ⟨q,hq,hx⟩ := b.mp ⟨⟨p,hp,mem⟩,zero⟩
            exact ⟨q,List.mem_append_right _ hq,hx⟩
        · rintro ⟨p,hp,mem⟩
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨hx,zero⟩ := a.mpr ⟨p,hp,mem⟩
            exact ⟨⟨t,List.mem_cons_self,hx⟩,zero⟩
          · obtain ⟨⟨q,hq,hx⟩,zero⟩ := b.mpr ⟨p,hp,mem⟩
            exact ⟨⟨q,List.mem_cons_of_mem _ hq,hx⟩,zero⟩
  obtain ⟨u,cu,hu,uc⟩ := refineList l props
  refine ⟨u,cu.trans (Nat.mul_le_mul_left r total),hu,?_⟩
  intro x nx
  rw [mem_zeroLocus_principalSection,cov _ nx]
  exact uc x nx

/-- Repeated cuts of bounded degree on the same projective model. -/
theorem projectiveDegreeCover.formSections {k : Type*} [Field k] {n M r : ℕ}
    {J : Ideal (Poly k n)} (h : projectiveDegreeCover J M)
    (forms : List (Poly k n)) (hom : ∀ F ∈ forms, F.IsHomogeneous r) (hr : 0 < r) :
    projectiveDegreeCover (J ⊔ Ideal.span {F | F ∈ forms}) (r^forms.length*M) := by
  induction forms generalizing J M with
  | nil => simpa using h
  | cons F forms ih =>
    have tail := ih (h.formSection (hom F List.mem_cons_self) hr)
      (fun f hf ↦ hom f (List.mem_cons_of_mem _ hf))
    have eq : {g | g ∈ F :: forms} = insert F {g | g ∈ forms} := by ext; simp
    simpa only [eq,Ideal.span_insert,← sup_assoc,List.length_cons,pow_succ,Nat.mul_assoc] using tail

theorem projectiveDegreeCover.linearSection {k : Type*} [Field k] {n M : ℕ}
    {J : Ideal (Poly k n)} (h : projectiveDegreeCover J M) {F : Poly k n} (hf : F.IsHomogeneous 1) :
    projectiveDegreeCover (J ⊔ Ideal.span {F}) M := by
  simpa using h.formSection hf (by decide)

/-- Any finite list of homogeneous linear cuts, in its original ambient
coordinates, preserves the degree budget. -/
theorem projectiveDegreeCover.linearSections {k : Type*} [Field k] {n M : ℕ}
    {J : Ideal (Poly k n)} (h : projectiveDegreeCover J M)
    (forms : List (Poly k n)) (linear : ∀ F ∈ forms, F.IsHomogeneous 1) :
    projectiveDegreeCover (J ⊔ Ideal.span {F | F ∈ forms}) M := by
  simpa using h.formSections forms linear (by decide)

end DimensionGrowth
