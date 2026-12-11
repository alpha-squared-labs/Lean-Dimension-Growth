/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ProjectionHeights
import Mathlib.Combinatorics.Nullstellensatz

/-! Bounded integral linear slices. Each proper cut has total reduced
degree at most the input degree. At most that many components must be
avoided when choosing the next row from the integer coefficient grid. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private theorem linForm_hom {k : Type*} [Field k] {n : ℕ} (z : Vec k n) : (linForm z).IsHomogeneous 1 :=
  (homogeneousSubmodule (Fin n) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _

private theorem linForm_nonzero {k : Type*} [Field k] {n : ℕ} {z : Vec k n} (hz : z ≠ 0) : linForm z ≠ 0 := by
  intro h
  apply hz
  funext i
  have eq := congrArg (eval (Pi.single i (1:k))) h
  simpa [linForm,Pi.single_apply,mul_ite] using eq

private theorem projective_nonzero_vector {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ}
    {P : Ideal (Poly k n)} (hp : IsProjectiveIdeal P) : ∃ z ∈ zeroLocus k P, z ≠ 0 := by
  let : P.IsPrime := hp.2.1
  obtain ⟨i,hi⟩ := hp.2.2
  by_contra! h
  apply hi
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) P]
  intro z hz
  simp [h _ hz]

private abbrev ProjectivePiece (k : Type*) [Field k] (n : ℕ) := Ideal (Poly k n) × ℕ × ℕ

private theorem length_le_degree_budget {k : Type*} [Field k] {n : ℕ}
    (S : List (ProjectivePiece k n)) (pos : ∀ u ∈ S, 0 < u.2.2) :
    S.length ≤ (S.map fun u ↦ u.2.2).sum := by
  induction S with
  | nil => simp
  | cons t s ih =>
    have hv := ih (fun u hu ↦ pos u (List.mem_cons_of_mem _ hu))
    have ht := pos t List.mem_cons_self
    simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

/-- Avoid any family of at most δ nonzero linear forms over a characteristic
zero field on the integer grid with entries between 0 and δ. -/
theorem bounded_integer_row {k : Type*} [Field k] [CharZero k] {n r δ : ℕ}
    (z : Fin r → Vec k n) (nz : ∀ j, z j ≠ 0) (budget : r ≤ δ) :
    ∃ row : Fin n → ℤ, (∀ j, (row j).natAbs ≤ δ) ∧
      ∀ j, eval (z j) (linForm (fun i ↦ (row i:k))) ≠ 0 := by
  classical
  let F := ∏ j, linForm (z j)
  have nf : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ linForm_nonzero (nz j)
  have hom : F.IsHomogeneous r := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
      IsHomogeneous.prod Finset.univ (fun j ↦ linForm (z j)) (fun _ ↦ 1) (fun j _ ↦ linForm_hom (z j))
  let T := (Finset.range (δ+1)).image (fun j : ℕ ↦ (j:k))
  have card : T.card = δ+1 := by
    rw [show T = (Finset.range (δ+1)).image (fun j : ℕ ↦ (j:k)) from rfl,Finset.card_image_of_injective _ (Nat.cast_injective (R := k)),Finset.card_range]
  have test : ∃ x : Vec k n, (∀ i, x i ∈ T) ∧ eval x F ≠ 0 := by
    by_contra! bad
    exact nf (eq_zero_of_eval_zero_at_prod_finset F (fun _ ↦ T) (fun i ↦ by
      rw [card]; exact Nat.lt_succ_of_le ((F.degreeOf_le_totalDegree i).trans (hom.totalDegree nf ▸ budget))) bad)
  obtain ⟨x,hx,v⟩ := test
  choose a ha value using fun i ↦ Finset.mem_image.mp (hx i)
  refine ⟨fun i ↦ (a i:ℤ),fun i ↦ by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp (ha i)),?_⟩
  intro j van
  have each : eval x (linForm (z j)) ≠ 0 := by
    rw [show F = ∏ j, linForm (z j) from rfl,map_prod,Finset.prod_ne_zero_iff] at v
    exact v _ (Finset.mem_univ _)
  apply each
  simpa only [linForm,map_sum,map_mul,eval_C,eval_X,Int.cast_natCast,value,mul_comm] using van

/-- One bounded integral row cuts every listed geometric component
properly. The bound is independent of their coefficients and dimensions. -/
private theorem proper_integer_row {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n δ : ℕ}
    (s : List (ProjectivePiece k n)) (budget : s.length ≤ δ) (prime : ∀ u ∈ s, IsProjectiveIdeal u.1) :
    ∃ row : Fin n → ℤ, (∀ j, (row j).natAbs ≤ δ) ∧
      ∀ u ∈ s, linForm (fun j ↦ (row j:k)) ∉ u.1 := by
  choose z lies nz using fun j : Fin s.length ↦ projective_nonzero_vector (prime _ (List.get_mem s j))
  obtain ⟨row,small,avoid⟩ := bounded_integer_row z nz budget
  refine ⟨row,small,?_⟩
  intro u hu hin
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hu
  exact avoid j (lies j _ (hj.symm ▸ hin))

private theorem cut_piece_list {k : Type*} [Field k] {n r : ℕ}
    (s : List (ProjectivePiece k n)) (F : Poly k n) (hf : F.IsHomogeneous 1)
    (prop : ∀ u ∈ s, IsProjectiveIdeal u.1 ∧ DimDegree u.1 u.2.1 u.2.2 ∧ u.2.1 < r+1 ∧ F ∉ u.1) :
    ∃ v : List (ProjectivePiece k n), (v.map fun u ↦ u.2.2).sum ≤ (s.map fun u ↦ u.2.2).sum ∧
      (∀ u ∈ v, IsProjectiveIdeal u.1 ∧ DimDegree u.1 u.2.1 u.2.2 ∧ 0 < u.2.2 ∧ u.2.1 < r) ∧
      ∀ x : Vec k n, x ≠ 0 → (∃ u ∈ s, x ∈ zeroLocus k u.1) → eval x F = 0 → ∃ u ∈ v, x ∈ zeroLocus k u.1 := by
  induction s with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons t s ih =>
    obtain ⟨ht,dt,lt,notmem⟩ := prop t List.mem_cons_self
    obtain ⟨v,budget,info,cov⟩ := properSection_components t.1 ht dt hf notmem (by decide)
    obtain ⟨w,bw,pw,cw⟩ := ih fun u hu ↦ prop u (List.mem_cons_of_mem _ hu)
    refine ⟨v++w,?_,?_,?_⟩
    · simpa using Nat.add_le_add (by simpa using budget : (v.map fun u ↦ u.2.2).sum ≤ t.2.2) bw
    · intro u hu
      rcases List.mem_append.mp hu with hv | hw
      · obtain ⟨_,hp,de,pos,deg⟩ := info u hv
        exact ⟨hp,deg,pos,by omega⟩
      · exact pw u hw
    · rintro x hx ⟨u,hu,on⟩ vanish
      rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨b,hb,xb⟩ := (cov x hx).mp ((mem_zeroLocus_principalSection _ _ _).mpr ⟨on,vanish⟩)
        exact ⟨b,List.mem_append_left _ hb,xb⟩
      · obtain ⟨b,hb,xb⟩ := cw x hx ⟨u,hu,on⟩ vanish
        exact ⟨b,List.mem_append_right _ hb,xb⟩

private theorem bounded_rows {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n δ : ℕ}
    (r : ℕ) (s : List (ProjectivePiece k n)) (budget : (s.map fun u ↦ u.2.2).sum ≤ δ)
    (good : ∀ u ∈ s, IsProjectiveIdeal u.1 ∧ DimDegree u.1 u.2.1 u.2.2 ∧ 0 < u.2.2 ∧ u.2.1 < r) :
    ∃ A : Matrix (Fin r) (Fin n) ℤ, (∀ i j, (A i j).natAbs ≤ δ) ∧
      ∀ x : Vec k n, (∃ u ∈ s, x ∈ zeroLocus k u.1) → intMap A x = 0 → x = 0 := by
  induction r generalizing s with
  | zero =>
    refine ⟨0,fun i ↦ Fin.elim0 i,?_⟩
    rintro _ ⟨u,hu,_⟩
    exact ((Nat.not_lt_zero _) (good u hu).2.2.2).elim
  | succ r ih =>
    obtain ⟨row,small,avoid⟩ := proper_integer_row s ((length_le_degree_budget s (fun u h ↦ (good u h).2.2.1)).trans budget)
      (fun u h ↦ (good u h).1)
    let F := linForm (fun j ↦ (row j:k))
    obtain ⟨v,bv,pv,cover⟩ := cut_piece_list s F (linForm_hom _) (fun u h ↦
      ⟨(good u h).1,(good u h).2.1,(good u h).2.2.2,avoid u h⟩)
    obtain ⟨A,smallA,kernel⟩ := ih v (bv.trans budget) pv
    let M : Matrix (Fin (r+1)) (Fin n) ℤ := fun i j ↦ Fin.cases (row j) (fun l ↦ A l j) i
    have rest i j : M i.succ j = A i j := by simp [M]
    refine ⟨M,Fin.cases small (fun i j ↦ (rest i j).symm ▸ smallA i j),?_⟩
    intro x on h
    by_contra nz
    have eq : eval x F = 0 := by
      have v : ∑ j, (row j:k)*x j = 0 := congrFun h 0
      simpa [F,linForm] using v
    exact nz (kernel x (cover x nz on eq) (funext fun i ↦ by
      have v := congrFun h i.succ
      simpa only [intMap,rest,Pi.zero_apply] using v))

/-- For any dimension-d integral projective variety of degree δ in
characteristic zero, d+1 linear forms with integer coefficients of absolute
value at most δ have no common projective zero on it. -/
theorem boundedProjectionCentre {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n d δ : ℕ}
    (I : Ideal (Poly k n)) (hi : IsProjectiveIdeal I) (deg : DimDegree I d δ) (pos : 0 < δ) :
    ∃ A : Matrix (Fin (d+1)) (Fin n) ℤ, (∀ i j, (A i j).natAbs ≤ δ) ∧
      ∀ x ∈ zeroLocus k I, intMap A x = 0 → x = 0 := by
  obtain ⟨A,b,h⟩ := bounded_rows (δ := δ) (d+1) [(I,d,δ)] (by simp) (by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨hi,deg,pos,Nat.lt_succ_self _⟩)
  exact ⟨A,b,fun x hx ↦ h x ⟨_,List.mem_singleton_self _,hx⟩⟩

end DimensionGrowth
