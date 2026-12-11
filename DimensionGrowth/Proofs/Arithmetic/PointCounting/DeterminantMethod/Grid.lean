/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Reductions
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Counting points of a constructible set on a product of finite coordinate sets. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped BigOperators NNReal

namespace DimensionGrowth

/-- Dimension of the polynomials of degree at most t as functions on S. -/
def affineHilbertFunction {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n)) (t : ℕ) : ℕ :=
  Module.finrank k ((restrictTotalDegree (Fin n) k t).map
    (Ideal.Quotient.mkₐ k (vanishingIdeal k S)).toLinearMap)

/-- Products of the coordinate interpolation polynomials separate the points
of the grid even when S is only locally closed or the grid has empty sides. -/
theorem grid_card_le_affineHilbertFunction {k : Type*} [Field k] {n L : ℕ}
    (S : Set (Vec k n)) (G : Fin n → Finset k) (hL : ∀ i, (G i).card ≤ L) :
    (S ∩ gridSet G).Finite ∧ (S ∩ gridSet G).ncard ≤ affineHilbertFunction S (n*(L-1)) := by
  classical
  let T := (Fintype.piFinset G).filter (· ∈ S)
  have hT : S ∩ gridSet G = (T : Set _) := by
    ext x
    simp [gridSet, T, and_comm]
  have hgrid (u : T) (i) : u.val i ∈ G i := (Fintype.mem_piFinset.mp
    (Finset.mem_filter.mp u.property).1) i
  let P (u : T) : Poly k n := ∏ i, ∏ z ∈ (G i).erase (u.val i), (X i-C z)
  have hdeg (u : T) : (P u).totalDegree ≤ n*(L-1) := calc
    _ ≤ ∑ i, (∏ z ∈ (G i).erase (u.val i), (X i-C z : Poly k n)).totalDegree :=
      totalDegree_finsetProd ..
    _ ≤ ∑ _i : Fin n, (L-1) := by
      refine Finset.sum_le_sum fun i _ ↦ (totalDegree_finsetProd ..).trans ?_
      calc
        _ ≤ ∑ _z ∈ (G i).erase (u.val i), 1 := Finset.sum_le_sum fun z _ ↦
          (totalDegree_sub_C_le (X i) z).trans_eq (totalDegree_X i)
        _ ≤ L-1 := by simpa [Finset.card_erase_of_mem (hgrid u i)] using Nat.sub_le_sub_right (hL i) 1
    _ = _ := by simp
  let I := vanishingIdeal k S
  let q := Ideal.Quotient.mkₐ k I
  let V := (restrictTotalDegree (Fin n) k (n*(L-1))).map q.toLinearMap
  let basisVec (u : T) : V := ⟨q (P u), P u, (mem_restrictTotalDegree _ _ _).mpr (hdeg u), rfl⟩
  have hval (u v : T) : eval u.val (P v) ≠ 0 ↔ u = v := by
    constructor
    · contrapose!
      intro huv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ huv (Subtype.ext h))
      have hmem := Finset.mem_erase.mpr ⟨hi, hgrid u i⟩
      simp only [P, map_prod, map_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero hmem (sub_self _))
    · rintro rfl
      simp only [P, map_prod, map_sub, eval_X, eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun z hz ↦
        sub_ne_zero.mpr (Finset.ne_of_mem_erase hz).symm
  have independent : LinearIndependent k basisVec := by
    refine Fintype.linearIndependent_iff.mpr fun c hc u ↦ ?_
    have hI (f : Poly k n) (hf : f ∈ I) : aeval u.val f = (0:k) :=
      (mem_vanishingIdeal_iff.mp hf) u.val (Finset.mem_filter.mp u.property).2
    let ev := Ideal.Quotient.liftₐ I (aeval u.val : Poly k n →ₐ[k] k) hI
    let E := ev.toLinearMap.comp V.subtype
    have h := congrArg E hc
    rw [map_sum, map_zero] at h
    simp_rw [map_smul] at h
    have he (v : T) : E (basisVec v) = eval u.val (P v) :=
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I (aeval u.val) hI) (P v)
    simp_rw [he, smul_eq_mul] at h
    rw [Finset.sum_eq_single u (fun v _ hv ↦ by
      rw [not_not.mp (mt (hval u v).mp (Ne.symm hv)), mul_zero])
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at h
    exact (mul_eq_zero.mp h).resolve_right ((hval u u).mpr rfl)
  rw [hT, Set.ncard_coe_finset]
  exact ⟨T.finite_toSet, by simpa [affineHilbertFunction, V, q, I] using independent.fintype_card_le_finrank⟩

/-- Rectangular hypersurface bound. The summand for i omits that side
altogether, which also applies to strongly unequal coordinate widths. -/
theorem hypersurfaceGrid_card {k : Type*} [Field k] {n : ℕ} (p : Poly k n) (hp : p ≠ 0)
    (G : Fin n → Finset k) :
    ({x | eval x p = 0} ∩ gridSet G).ncard ≤
      ∑ i, p.degreeOf i * ∏ j ∈ Finset.univ.erase i, (G j).card := by
  classical
  let T := (Fintype.piFinset G).filter (fun x ↦ eval x p = 0)
  have hT : {x | eval x p = 0} ∩ gridSet G = (T : Set _) := by
    ext x
    simp [gridSet, T, and_comm]
  rw [hT, Set.ncard_coe_finset]
  by_cases hG : ∀ i, (G i).Nonempty
  · have hpos : 0 < ∏ i, ((G i).card : ℚ≥0) := Finset.prod_pos fun i _ ↦ by
      exact_mod_cast (hG i).card_pos
    have h := (div_le_iff₀ hpos).mp (schwartz_zippel_sum_degreeOf hp G)
    rw [Finset.sum_mul] at h
    have hterm (i : Fin n) : (p.degreeOf i / (G i).card : ℚ≥0) * ∏ j, ((G j).card : ℚ≥0) =
        (p.degreeOf i:ℚ≥0) * ∏ j ∈ Finset.univ.erase i, ((G j).card : ℚ≥0) := by
      rw [← Finset.mul_prod_erase _ (fun j ↦ ((G j).card:ℚ≥0)) (Finset.mem_univ i), ← mul_assoc,
        div_mul_cancel₀ _ (by exact_mod_cast (hG i).card_pos.ne')]
    simp_rw [hterm] at h
    exact_mod_cast h
  · obtain ⟨i, hi⟩ := not_forall.mp hG
    have hempty : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
      hi ⟨u i, Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1 i⟩
    simp [hempty]

/-- A bounded chart presentation turns any nonzero vanishing equation into
one of bounded degree. A nonempty chart with only zero equations contains
a principal open and cannot satisfy the given relation. -/
theorem bounded_equation_of_equation {k : Type*} [Field k] [Infinite k] {b n : ℕ}
    (S : Set (Vec k n)) (hS : complexity S b) (F : Poly k n) (hF0 : F ≠ 0)
    (hF : F ∈ vanishingIdeal k S) :
    ∃ P : Poly k n, P ≠ 0 ∧ P.totalDegree ≤ b*b ∧ ∀ x ∈ S, eval x P = 0 := by
  classical
  obtain ⟨_, parts, hlen, hb, hs⟩ := hS
  have chart (j : Fin parts.length) :
      ∃ Q : Poly k n, Q ≠ 0 ∧ Q.totalDegree ≤ b ∧
        ∀ x ∈ (parts.get j).carrier, eval x Q = 0 := by
    let U := parts.get j
    have hj : U ∈ parts := parts.get_mem j
    rcases U.carrier.eq_empty_or_nonempty with hU | ⟨u, hu⟩
    · exact ⟨1, one_ne_zero, by simp, fun x hx ↦ (hU ▸ hx : x ∈ (∅ : Set _)).elim⟩
    by_cases h : ∃ Q ∈ U.equations, Q ≠ 0
    · obtain ⟨Q, hQ, hQ0⟩ := h
      exact ⟨Q, hQ0, (hb U hj).2 Q (List.mem_append_left _ hQ), fun _ hx ↦ hx.1 Q hQ⟩
    have hQ (Q) (hQ : Q ∈ U.equations) : Q = 0 := by
      by_contra hne
      exact h ⟨Q, hQ, hne⟩
    have hnz : U.inequations.prod ≠ 0 := List.prod_ne_zero (fun h0 ↦ (hu.2 0 h0) (map_zero _))
    have vanish : F * U.inequations.prod = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [map_mul, map_zero]
      by_cases hz : eval x U.inequations.prod = 0
      · rw [hz, mul_zero]
      have hx : x ∈ U.carrier := ⟨fun Q hq ↦ by rw [hQ Q hq, map_zero], fun Q hq heval ↦ by
        apply hz
        rw [map_list_prod, List.prod_eq_zero_iff]
        exact List.mem_map.mpr ⟨Q, hq, heval⟩⟩
      have hFx : eval x F = 0 := (mem_vanishingIdeal_iff.mp hF) x (hs ▸ ⟨U, hj, hx⟩)
      rw [hFx, zero_mul]
    exact ((mul_ne_zero hF0 hnz) vanish).elim
  choose P hnz hdeg hvan using chart
  refine ⟨∏ j, P j, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hnz j), ?_, ?_⟩
  · calc
      _ ≤ ∑ j, (P j).totalDegree := totalDegree_finsetProd ..
      _ ≤ ∑ _j : Fin parts.length, b := Finset.sum_le_sum (fun j _ ↦ hdeg j)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right b hlen
  · intro x hx
    obtain ⟨U, hU, hxU⟩ := hs ▸ hx
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hU
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hvan j x hxU)

/-- Every proper bounded-complexity constructible set lies on a hypersurface
of degree at most b². -/
theorem bounded_equation_of_dim_lt {k : Type*} [Field k] [Infinite k] {b n e : ℕ}
    (S : Set (Vec k n)) (hS : complexity S b) (he : dimAtMost S e) (hen : e < n) :
    ∃ P : Poly k n, P ≠ 0 ∧ P.totalDegree ≤ b*b ∧ ∀ x ∈ S, eval x P = 0 := by
  rcases he with rfl | ⟨d, hd, hde⟩
  · exact ⟨1, one_ne_zero, by simp, by simp⟩
  have hI : vanishingIdeal k S ≠ ⊥ := by
    intro h
    rw [affineDim, h, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin] at hd
    have hnd : n = d := by exact_mod_cast hd
    omega
  obtain ⟨F, hF, hF0⟩ := (Submodule.ne_bot_iff _).mp hI
  exact bounded_equation_of_equation S hS F hF0 hF

/-- The uniform BOX exponent for codimension one over any infinite field.
The same bound applies to sets of smaller dimension. -/
theorem properGrid_card {k : Type*} [Field k] [Infinite k] {b n e L : ℕ}
    (S : Set (Vec k n)) (G : Fin n → Finset k) (hb : complexity S b) (he : dimAtMost S e)
    (hen : e < n) (hG : ∀ i, (G i).card ≤ L) :
    (S ∩ gridSet G).ncard ≤ n*(b*b)*L^(n-1) := by
  classical
  obtain ⟨p, hp, hd, hv⟩ := bounded_equation_of_dim_lt S hb he hen
  have hsub : S ∩ gridSet G ⊆ {x | eval x p = 0} ∩ gridSet G :=
    fun x hx ↦ ⟨hv x hx.1, hx.2⟩
  have hfin := (grid_card_le_affineHilbertFunction {x | eval x p = 0} G hG).1
  apply (Set.ncard_le_ncard hsub hfin).trans
  apply (hypersurfaceGrid_card p hp G).trans
  calc
    _ ≤ ∑ _i : Fin n, b*b*L^(n-1) := by
      refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul ((degreeOf_le_totalDegree p i).trans hd) ?_
      calc
        _ ≤ ∏ _j ∈ Finset.univ.erase i, L := Finset.prod_le_prod (fun j _ ↦ hG j)
        _ = _ := by simp
    _ = _ := by simp [Nat.mul_assoc]

/-- Codimensions zero and one are already covered. A uniform degree-filtered
Hilbert bound in the remaining dimensions suffices for the full grid estimate. -/
theorem gridBound_of_affineHilbertBound (b n : ℕ)
    (hilbert : ∃ A : ℝ, 0 ≤ A ∧ ∀ (k : Type) [Field k] [IsAlgClosed k]
      (S : Set (Vec k n)) (e t : ℕ), e+1 < n → complexity S b → dimAtMost S e →
      (affineHilbertFunction S t : ℝ) ≤ A*((t+1:ℕ):ℝ)^e) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n))
      (G : Fin n → Finset k) (e L : ℕ), 1 ≤ L → complexity S b → dimAtMost S e →
      (∀ i, (G i).card ≤ L) → CardBound (S ∩ gridSet G) (C*L^e) := by
  obtain ⟨A, hA, hHilbert⟩ := hilbert
  let C := max (max 1 ((n*(b*b):ℕ):ℝ)) (A*((n+1:ℕ):ℝ)^n)
  have hc1 : 1 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hc2 : ((n*(b*b):ℕ):ℝ) ≤ C := (le_max_right ..).trans (le_max_left ..)
  refine ⟨C, ?_⟩
  intro k _ _ S G e L hL hb he hG
  obtain ⟨hfin, hcard⟩ := grid_card_le_affineHilbertFunction S G hG
  refine ⟨hfin, ?_⟩
  by_cases hen : e+1 < n
  · have hdeg : n*(L-1)+1 ≤ (n+1)*L := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left n (Nat.sub_le _ _)) hL
    calc
      _ ≤ (affineHilbertFunction S (n*(L-1)):ℝ) := by exact_mod_cast hcard
      _ ≤ _ := hHilbert k S e _ hen hb he
      _ ≤ A*((((n+1:ℕ):ℝ))*L)^e := by
        gcongr
        exact_mod_cast hdeg
      _ = (A*((n+1:ℕ):ℝ)^e)*L^e := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 n)
          (by omega : e ≤ n)) hA).trans (le_max_right ..)
  by_cases hproper : e < n
  · have hj : n-1 = e := by omega
    have h := properGrid_card S G hb he hproper hG
    rw [hj] at h
    exact (show ((S ∩ gridSet G).ncard:ℝ) ≤ ((n*(b*b):ℕ):ℝ)*(L:ℝ)^e by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_right hc2 (by positivity))
  · have hsub : S ∩ gridSet G ⊆ (Fintype.piFinset G : Set _) :=
      fun _ hx ↦ Fintype.mem_piFinset.mpr hx.2
    have hcount : (S ∩ gridSet G).ncard ≤ L^n := calc
      _ ≤ (Fintype.piFinset G : Set _).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ∏ i, (G i).card := by rw [Set.ncard_coe_finset, Fintype.card_piFinset]
      _ ≤ ∏ _i : Fin n, L := Finset.prod_le_prod (fun i _ ↦ hG i)
      _ = _ := by simp
    have hLe : L^n ≤ L^e := Nat.pow_le_pow_right hL (Nat.le_of_not_gt hproper)
    exact (show ((S ∩ gridSet G).ncard : ℝ) ≤ (L:ℝ)^e by exact_mod_cast hcount.trans hLe).trans
      (le_mul_of_one_le_left (by positivity) hc1)

open scoped Classical in
/-- A subspace of dimension e meets an arbitrary coordinate grid of side
at most L in at most L^e points. The indexing objects may be original lifts
when reduction is injective on the selected finite set. -/
theorem linearGrid_card {k α : Type*} [Field k] {n : ℕ}
    (W : Submodule k (Vec k n)) (T : Finset α) (red : α → Vec k n)
    (hinj : Set.InjOn red T) (hW : ∀ x ∈ T, red x ∈ W) {L : ℝ} (hL : 1 ≤ L)
    (hgrid : ∀ i, ((T.image (fun x ↦ red x i)).card:ℝ) ≤ L) :
    (T.card:ℝ) ≤ L^(Module.finrank k W) := by
  let coord (i : Fin n) : Module.Dual k W := (LinearMap.proj i).comp W.subtype
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' k coord
  let := Finite.of_injective a ha
  let := Fintype.ofFinite ι
  have hdim : Fintype.card ι ≤ Module.finrank k W := by simpa using hli.fintype_card_le_finrank
  let G (i : ι) := T.image (fun x ↦ red x (a i))
  have h : T.card ≤ (Fintype.piFinset G).card := by
    apply Finset.card_le_card_of_injOn (fun x i ↦ red x (a i))
    · exact fun x hx ↦ Fintype.mem_piFinset.mpr (fun i ↦ Finset.mem_image_of_mem _ hx)
    · intro x hx y hy heq
      let z : W := ⟨red x-red y, W.sub_mem (hW x hx) (hW y hy)⟩
      let ev := Module.Dual.eval k W z
      have hker : Submodule.span k (Set.range (coord ∘ a)) ≤ LinearMap.ker ev := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact sub_eq_zero.mpr (congrFun heq i)
      rw [hspan] at hker
      apply hinj hx hy
      exact funext fun i ↦ sub_eq_zero.mp (hker (Submodule.subset_span (Set.mem_range_self i)))
  calc
    (T.card:ℝ) ≤ (Fintype.piFinset G).card := by exact_mod_cast h
    _ = ∏ i, ((G i).card:ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ _i : ι, L := Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hgrid (a i))
    _ = L^(Fintype.card ι) := by simp
    _ ≤ _ := pow_le_pow_right₀ hL hdim

end DimensionGrowth
