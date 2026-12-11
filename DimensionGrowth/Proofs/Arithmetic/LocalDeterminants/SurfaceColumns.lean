/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFiltration
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalJets
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Lifting the filtered complement and the tangent summand to the original
integral evaluation matrix at each precision in the strong coefficient-height cutoff. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

variable {R : Type*} [CommRing R]

private def residueSpan {ι : Type*} (I : Ideal R) (W : Submodule R (ι → R)) :
    Submodule R (ι → R) where
  carrier := {v | ∃ z ∈ W, ∀ i, v i-z i ∈ I}
  zero_mem' := ⟨0, W.zero_mem, by simp⟩
  add_mem' := by
    rintro v z ⟨u, hu, hv⟩ ⟨s, hs, hz⟩
    exact ⟨u+s, W.add_mem hu hs, fun i ↦ by
      simpa [add_sub_add_comm] using I.add_mem (hv i) (hz i)⟩
  smul_mem' := by
    rintro a v ⟨u, hu, hv⟩
    exact ⟨a • u, W.smul_mem a hu, fun i ↦ by simpa [mul_sub] using I.mul_mem_left a (hv i)⟩

private def tangentPoly {n : ℕ} (g : Poly R n) (a : Vec R n) : Poly R n :=
  ∑ s, C (eval a (pderiv s g)) * (X s - C (a s))

private theorem tangentPoly_eval {n : ℕ} (g : Poly R n) (a x : Vec R n) :
    eval x (tangentPoly g a) = jetLinear g a (x-a) := by simp [tangentPoly, jetLinear]

private theorem tangentPoly_degree {n : ℕ} (g : Poly R n) (a : Vec R n) :
    (tangentPoly g a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by
    rw [totalDegree_C, zero_add]
    have hx : (X i : Poly R n).totalDegree ≤ 1 := by
      simpa [X] using totalDegree_monomial_le (Finsupp.single i 1) (1:R)
    exact (totalDegree_sub ..).trans (max_le hx (by simp)))

private theorem degree_of_same_support {S : Type*} [CommRing S] {n : ℕ} {a : Poly R n}
    {b : Poly S n} (h : a.support = b.support) : a.totalDegree = b.totalDegree := by
  simp only [totalDegree, h]

/-- At precision `2*w+q`, the degree-t evaluation matrix has an approximation
by the filtered complement together with the two-parameter tangent jets. -/
theorem surfaceJet_columns {k : Type*} [Field k] {m : ℕ} (red : R →+* k)
    (surj : Function.Surjective red) (g : Poly R 3) (x : Fin m → Vec R 3) (o : Fin m)
    (hg : g.totalDegree = 3) (hd : (MvPolynomial.map red g).totalDegree = 3)
    (hir : Irreducible (geometric (MvPolynomial.map red g))) (hx : jetContext red g x)
    {t w : ℕ} (ht : 3 ≤ t) (hw : w ≤ t) (q : ℕ)
    (d : Fin m → Fin 3 → ℕ) (hd' : ∀ l, ∑ s, d l s ≤ t) :
    columnApproximation (RingHom.ker red) (Matrix.of (fun i l ↦ ∏ s, x i s ^ d l s))
      (2*w+q) (cubicPieceRank t-cubicPieceRank (t-w)+(q+1).choose 2) := by
  classical
  let I := RingHom.ker red
  let L := tangentPoly g (x o)
  let L₀ := MvPolynomial.map red L
  let G := MvPolynomial.map red g
  have hL : L.totalDegree ≤ 1 := tangentPoly_degree ..
  have hl : L₀.totalDegree ≤ 1 := (Finset.sup_mono (support_map_subset red L)).trans hL
  obtain ⟨hz, y, hy, s, hs⟩ := hx
  have hg' : red (eval (x o) (pderiv s g)) ≠ 0 := by
    rw [map_eval, ← pderiv_map, show red ∘ x o = y from funext (hy o)]
    exact hs
  have hl0 : L₀ ≠ 0 := by
    let z (i : Fin 3) := red (x o i) + if i = s then 1 else 0
    have hval : eval z L₀ = red (eval (x o) (pderiv s g)) := by
      simp [L₀, L, tangentPoly, map_sum, z]
    exact fun h ↦ hg' (hval.symm.trans (h ▸ map_zero _))
  obtain ⟨c, B, hcard, hB, hdec⟩ := cubicTangent_complement G L₀ (irreducible_of_geometric hir) hd hl hl0 hw
  choose B' hBmap hBs using fun i ↦ liftPolynomial_support red surj (B i)
  obtain ⟨V, hV⟩ := smoothJetGenerators surj ⟨hz, y, hy, s, hs⟩ o w q
  let T := jetExponents 2 q
  let E : Fin c ⊕ T → Fin m → R := Sum.elim (fun l i ↦ eval (x i) (B' l)) (fun d ↦ V d.val)
  let W := Submodule.span R (Set.range E)
  let P := I^(2*w+q)
  let W' := residueSpan P W
  have card : Fintype.card (Fin c ⊕ T) = cubicPieceRank t-cubicPieceRank (t-w)+(q+1).choose 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, T, surfaceJet_count]
    omega
  rw [← card]
  apply columnApproximation_of_evalSpan x I (2*w+q) t E _ d hd'
  intro f hf
  have approx := liftEvaluationSpan I x W' t 0 (2*w+q)
  suffices step : ∀ p : Poly R 3, p.totalDegree ≤ t →
      ∃ v ∈ W', ∃ err : Poly R 3, err.totalDegree ≤ t ∧ (∀ a, err.coeff a ∈ I) ∧
        ∀ i, eval (x i) p = v i + eval (x i) err by
    obtain ⟨v, ⟨u, hu, hvu⟩, hv⟩ := approx (fun r _ ↦ by simpa using step) f hf
    exact ⟨u, hu, fun i ↦ by simpa using P.add_mem (hv i) (hvu i)⟩
  intro p hp
  obtain ⟨a, f₀, h₀, hqdeg, hhdeg, hdecomp⟩ := hdec (MvPolynomial.map red p)
    ((Finset.sup_mono (support_map_subset red p)).trans hp)
  choose a' ha' using fun i ↦ surj (a i)
  obtain ⟨F, hFmap, hFs⟩ := liftPolynomial_support red surj f₀
  obtain ⟨H, hHmap, hHs⟩ := liftPolynomial_support red surj h₀
  let S := ∑ i, a' i • B' i
  let M := L^w*F
  let err := p - S - M - g*H
  have hS : S.totalDegree ≤ t := totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_smul_le ..).trans ((degree_of_same_support (hBs i)).le.trans (hB i))
  have hM : M.totalDegree ≤ t := by
    have hpow : (L^w).totalDegree ≤ w := (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left w hL)
    have hF := (degree_of_same_support hFs).le.trans hqdeg
    exact (totalDegree_mul ..).trans (by omega)
  have hH : (g*H).totalDegree ≤ t := by
    have hh := (degree_of_same_support hHs).le.trans hhdeg
    exact (totalDegree_mul ..).trans (by omega)
  have hvalS : (fun i ↦ eval (x i) S) ∈ W := by
    have he : (fun i ↦ eval (x i) S) = ∑ j, a' j • E (.inl j) := by
      funext i; simp [S, E, Finset.sum_apply, smul_eq_C_mul]
    rw [he]
    exact W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span (Set.mem_range_self (f := E) (Sum.inl j)))
  have hvalM : (fun i ↦ eval (x i) M) ∈ W' := by
    obtain ⟨a, ha⟩ := hV F
    refine ⟨∑ d : T, a d.val • E (.inr d),
      W.sum_mem (fun d _ ↦ W.smul_mem _ (Submodule.subset_span (Set.mem_range_self (f := E) (Sum.inr d)))), fun i ↦ ?_⟩
    simp only [M, map_mul, map_pow, L, tangentPoly_eval, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, E, Sum.elim_inr, Finset.sum_coe_sort T (fun d ↦ a d * V d i)]
    exact ha i
  refine ⟨(fun i ↦ eval (x i) S) + (fun i ↦ eval (x i) M),
    W'.add_mem ⟨_, hvalS, by simp⟩ hvalM, err, ?_, ?_, fun i ↦ ?_⟩
  · exact (totalDegree_sub ..).trans (max_le ((totalDegree_sub ..).trans
      (max_le ((totalDegree_sub ..).trans (max_le hp hS)) hM)) hH)
  · have hzero : MvPolynomial.map red err = 0 := by
      simp only [err, S, M, smul_eq_C_mul, map_sub, map_mul, map_sum, map_pow,
        map_C, ha', hBmap, hFmap, hHmap]
      rw [hdecomp]
      simp only [G, L₀, smul_eq_C_mul]
      ring
    intro a
    simpa [I, RingHom.mem_ker, coeff_map] using congrArg (fun p : Poly k 3 ↦ p.coeff a) hzero
  · simp [err, hz]

end DimensionGrowth
