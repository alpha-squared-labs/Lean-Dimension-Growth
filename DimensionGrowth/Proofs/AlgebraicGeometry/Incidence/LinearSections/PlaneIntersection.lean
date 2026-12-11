/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The plane Bézout inequality needed for the auxiliary conic cover.
Evaluation takes place at the original projective points. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

private theorem separator {k : Type*} [Field k] {n : ℕ} (x y : Point k n) (h : x ≠ y) :
    ∃ L : Poly k n, L.IsHomogeneous 1 ∧ eval x.rep L ≠ 0 ∧ eval y.rep L = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, y.rep j ≠ 0 := by
    by_contra! hz
    exact y.rep_ne_zero (funext hz)
  obtain ⟨i, hi⟩ : ∃ i, y.rep j * x.rep i ≠ y.rep i * x.rep j := by
    by_contra! hz
    apply h
    rw [← x.mk_rep, ← y.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr
    refine ⟨x.rep j / y.rep j, funext fun i ↦ ?_⟩
    change x.rep j / y.rep j * y.rep i = x.rep i
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hj).mpr
    simpa only [mul_comm] using (hz i).symm
  exact ⟨C (y.rep j)*X i - C (y.rep i)*X j,
    (isHomogeneous_C_mul_X (y.rep j) i).sub (isHomogeneous_C_mul_X (y.rep i) j),
    by simpa only [map_sub, map_mul, eval_C, eval_X, sub_ne_zero] using hi,
    by simp [mul_comm]⟩

/-- A degree-t form separating a chosen point from any finite set of
other projective points. The scalar representatives may be arbitrary. -/
theorem homogeneous_projective_separator {k : Type*} [Field k] {n : ℕ}
    (S : Finset (Point k n)) (t : ℕ) (ht : S.card ≤ t) (x : S) :
    ∃ P : Poly k n, P.IsHomogeneous t ∧ eval x.val.rep P ≠ 0 ∧
      ∀ y : S, y ≠ x → eval y.val.rep P = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, x.val.rep j ≠ 0 := by
    by_contra! hz
    exact x.val.rep_ne_zero (funext hz)
  have factor (y : S) : ∃ L : Poly k n, L.IsHomogeneous 1 ∧ eval x.val.rep L ≠ 0 ∧
      (y ≠ x → eval y.val.rep L = 0) := by
    by_cases he : y = x
    · exact ⟨X j, isHomogeneous_X k j, by simpa using hj, fun hn ↦ (hn he).elim⟩
    obtain ⟨L,hl,hx,hy⟩ := separator x.val y.val (fun h ↦ he (Subtype.ext h.symm))
    exact ⟨L,hl,hx,fun _ ↦ hy⟩
  choose L hL hpos hzero using factor
  let P := (∏ y : S, L y) * X j^(t-S.card)
  refine ⟨P, ?_, ?_, ?_⟩
  · have hprod : (∏ y : S, L y).IsHomogeneous S.card := by
      simpa using IsHomogeneous.prod Finset.univ L (fun _ ↦ 1) (fun y _ ↦ hL y)
    simpa only [Nat.add_sub_of_le ht] using
      IsHomogeneous.mul hprod (isHomogeneous_X_pow (R := k) j (t-S.card))
  · simp only [P, map_mul, map_prod, map_pow, eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun y _ ↦ hpos y) (pow_ne_zero _ hj)
  · intro y hy
    simp only [P, map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ y) (hzero y hy), zero_mul]

/-- Every finite set of rational projective intersections of an irreducible
plane curve and a form not divisible by its equation has at most δm points. -/
theorem projectivePlaneIntersection_card {k : Type*} [Field k] {δ m : ℕ} {F G : Poly k 3}
    (hf : F.IsHomogeneous δ) (hi : Irreducible F) (hg : G.IsHomogeneous m) (hnd : ¬ F ∣ G)
    (S : Finset (Point k 3)) (hF : ∀ x ∈ S, x ∈ hypersurface F)
    (hG : ∀ x ∈ S, x ∈ hypersurface G) : S.card ≤ δ*m := by
  classical
  let t := S.card+δ+m
  have ht : m ≤ t := by dsimp only [t]; omega
  let I := Ideal.span {F}
  have : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let R := Poly k 3 ⧸ I
  let π := Ideal.Quotient.mkₐ k I
  let V (j : ℕ) := (homogeneousSubmodule (Fin 3) k j).map π.toLinearMap
  have finite (j : ℕ) : Module.Finite k (V j) := Module.Finite.map _ _
  let φ (x : S) := Ideal.Quotient.liftₐ I (aeval x.val.rep : Poly k 3 →ₐ[k] k) (by
    intro g hg'
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hg'
    change eval x.val.rep (F*a) = 0
    rw [map_mul, show eval x.val.rep F = 0 from hF x.val x.property, zero_mul])
  let ev : V t →ₗ[k] (S → k) := LinearMap.pi (fun x ↦ (φ x).toLinearMap.comp (V t).subtype)
  have hsurj : Function.Surjective ev := by
    choose P hp hn hz using homogeneous_projective_separator S t (by dsimp only [t]; omega)
    let p (x : S) : V t := ⟨π (P x), P x, hp x, rfl⟩
    have evalP (y x : S) : ev (p x) y = eval y.val.rep (P x) := rfl
    intro f
    refine ⟨∑ x, (f x / eval x.val.rep (P x)) • p x, funext fun y ↦ ?_⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalP]
    rw [Finset.sum_eq_single y (fun x _ hx ↦ by rw [hz x y hx.symm, mul_zero]) (by simp),
      div_mul_cancel₀ _ (hn y)]
  let μ : V (t-m) →ₗ[k] V t := (((LinearMap.mulLeft k (π G)).comp (V (t-m)).subtype).codRestrict
    (V t) (by
      intro x
      obtain ⟨a, ha, h⟩ := x.property
      refine ⟨G*a, ?_, ?_⟩
      · change (G*a).IsHomogeneous t
        simpa only [Nat.add_sub_of_le ht] using IsHomogeneous.mul hg ha
      · exact (map_mul π G a).trans (congrArg (π G * ·) h)))
  have hπG : π G ≠ 0 := fun h ↦ hnd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hinj : Function.Injective μ := fun x y h ↦ Subtype.ext (mul_left_cancel₀ hπG
    (congrArg Subtype.val h))
  have hker : LinearMap.range μ ≤ LinearMap.ker ev := by
    rintro _ ⟨z, rfl⟩
    apply funext
    intro x
    change φ x (π G * (z:R)) = 0
    rw [map_mul, show φ x (π G) = 0 from hG x.val x.property, zero_mul]
  have hdim := Submodule.finrank_mono hker
  rw [LinearMap.finrank_range_of_inj hinj] at hdim
  have hfull := ev.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_fintype_fun_eq_card,
    Fintype.card_coe] at hfull
  have shift : finrank k (V t) = finrank k (V (t-m)) + δ*m := by
    change hilbertFunction I t = hilbertFunction I (t-m) + δ*m
    have hδ : δ ≤ t-m := by dsimp only [t]; omega
    rw [hypersurface_hilbertFunction_sum (d := 1) hf hi.ne_zero t (by omega),
      hypersurface_hilbertFunction_sum (d := 1) hf hi.ne_zero (t-m) hδ]
    simp only [Nat.choose_one_right]
    have he (i : ℕ) (h : i ∈ Finset.range δ) : t+1-i = (t-m+1-i)+m := by
      have := Finset.mem_range.mp h
      omega
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib]
    simp
  omega

end DimensionGrowth
