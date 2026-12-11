/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.AmbientSexticSingularities
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The Hilbert function of an integral curve of minimal degree.
By Bézout, evaluation at any `δ+1` distinct points detects every
nonzero linear section of a curve of degree `δ`. Separating their
values computes each homogeneous piece. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Evaluating at more than `rδ` distinct points detects every
surviving degree-`r` section of an integral degree-`δ` curve. -/
theorem integralCurve_hilbertUpper (I : Ideal (Poly k n)) {δ : ℕ}
    (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 δ) (infinite : (idealPoints I).Infinite)
    (r : ℕ) : hilbertFunction I r≤r*δ+1 := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | pos
  · simp [projectiveIdeal_hilbertZero I prime]
  by_contra! large
  obtain ⟨S,inside,size⟩ := infinite.exists_subset_card_eq (r*δ+1)
  have bound := curve_markedPoint_bezout I prime degree pos S ∅ (fun q ↦ inside q.property)
    (fun j ↦ (Finset.notMem_empty _ j.property).elim) (size.trans_lt large)
  simp [size] at bound

private theorem valueSeparators_hilbertLower (I : Ideal (Poly k n)) (S : Finset (Point k n))
    (on : ∀ q : S,q.val∈idealPoints I) {r : ℕ} (F : S → Poly k n)
    (hom : ∀ q,(F q).IsHomogeneous r) (nz : ∀ q,eval q.val.rep (F q)≠0)
    (van : ∀ i j : S,j≠i → eval j.val.rep (F i)=0) : S.card≤hilbertFunction I r := by
  classical
  let π := Ideal.Quotient.mkₐ k I
  let V := (homogeneousSubmodule (Fin n) k r).map π.toLinearMap
  let ev (q : S) := Ideal.Quotient.liftₐ I (aeval q.val.rep : Poly k n →ₐ[k] k) (fun f hf ↦ on q f hf)
  let e := LinearMap.pi (fun q : S ↦ (ev q).toLinearMap.comp V.subtype)
  let z (q : S) : V := ⟨π (F q),F q,hom q,rfl⟩
  have val (q p : S) : e (z q) p=eval p.val.rep (F q) := rfl
  have onto : Function.Surjective e := by
    intro g
    refine ⟨∑ q, (g q/eval q.val.rep (F q)) • z q,funext fun p ↦ ?_⟩
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,val]
    rw [Finset.sum_eq_single p (fun q _ different ↦ by rw [van q p different.symm,mul_zero]) (by simp),
      div_mul_cancel₀ _ (nz p)]
  let _ : Module.Finite k V := Module.Finite.map _ _
  have bound := LinearMap.finrank_le_finrank_of_surjective onto
  rw [finrank_fintype_fun_eq_card,Fintype.card_coe] at bound
  exact bound

/-- Suppose the linear span of an integral degree-`δ` projective
curve has projective dimension `δ`. Over an algebraically closed
field its coordinate Hilbert function is exactly `δt+1` at all degrees. -/
theorem minimalDegreeCurve_hilbertFunction [IsAlgClosed k] (I : Ideal (Poly k n)) {δ : ℕ}
    (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 δ) (pos : 0<δ)
    (minimal : hilbertFunction I 1=δ+1) (t : ℕ) : hilbertFunction I t=t*δ+1 := by
  classical
  have infinite := projectivePoints_infinite_of_hilbertOne I prime (by omega)
  obtain ⟨E,onE,cardE⟩ := infinite.exists_subset_card_eq (δ+1)
  have separate (q : E) : ∃ F : Poly k n,F.IsHomogeneous 1 ∧ F∉I ∧ eval q.val.rep F≠0 ∧
      ∀ p∈E,p≠q.val → eval p.rep F=0 := by
    let A := E.erase q.val
    have size : A.card=δ := by have h := Finset.card_erase_add_one q.property; change A.card+1=E.card at h; omega
    obtain ⟨F,hom,proper,van⟩ := exists_form_through_of_card_lt_hilbert (r:=1) I A
      (fun x ↦ onE (Finset.mem_of_mem_erase x.property)) (by omega)
    have cuts (p) (hp : p∈E) (diff : p≠q.val) : eval p.rep F=0 := van ⟨p,Finset.mem_erase.mpr ⟨diff,hp⟩⟩
    refine ⟨F,hom,proper,fun zero ↦ ?_,cuts⟩
    obtain ⟨finite,bound⟩ := curve_proper_linear_cut I prime degree F hom proper
    have inc : (E : Set _)⊆idealPoints I∩hypersurface F := by
      intro p hp
      refine ⟨onE hp,?_⟩
      by_cases eq : p=q.val
      · exact eq ▸ zero
      · exact cuts p hp eq
    have count := Set.ncard_le_ncard inc finite
    rw [Set.ncard_coe_finset,cardE] at count
    omega
  choose F hom proper nz cut using separate
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<E.card by omega)
  let q : E := ⟨p,hp⟩
  let S := E.erase p
  let J := I ⊔ Ideal.span {F q}
  have size : S.card=δ := by have h := Finset.card_erase_add_one hp; change S.card+1=E.card at h; omega
  let lift (j : S) : E := ⟨j.val,Finset.mem_of_mem_erase j.property⟩
  have onJ (j : S) : j.val∈idealPoints J := (mem_zeroLocus_principalSection I _ _).mpr
    ⟨onE (lift j).property,cut q j.val (lift j).property (Finset.ne_of_mem_erase j.property)⟩
  have lower (m : ℕ) : δ≤hilbertFunction J (m+1) := by
    rw [←size]
    apply valueSeparators_hilbertLower J S onJ (fun j ↦ F (lift j)^(m+1))
    · intro j
      simpa only [one_mul,mul_one] using (hom (lift j)).pow (m+1)
    · intro j
      rw [map_pow]
      exact pow_ne_zero _ (nz (lift j))
    · intro i j different
      rw [map_pow,cut (lift i) j.val (lift j).property (fun e ↦ different (Subtype.ext e)),zero_pow (by omega)]
  induction t with
  | zero => simp [projectiveIdeal_hilbertZero I prime]
  | succ m ih =>
    have difference := section_hilbertFunction I prime (hom q) (proper q) m
    have upper := integralCurve_hilbertUpper I prime degree infinite (m+1)
    change hilbertFunction J (m+1)+hilbertFunction I m=hilbertFunction I (m+1) at difference
    have low := lower m
    rw [ih] at difference
    rw [Nat.succ_mul] at upper ⊢
    omega

/-- A spanning integral cubic in projective three-space has Hilbert
function `3t+1` before any identification with a twisted cubic. -/
theorem nondegenerateSpaceCubic_hilbertFunction [IsAlgClosed k] (I : Ideal (Poly k 4))
    (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 3) (spans : ∀ L∈I,L.IsHomogeneous 1 → L=0)
    (t : ℕ) : hilbertFunction I t=3*t+1 := by
  simpa only [Nat.mul_comm t 3] using minimalDegreeCurve_hilbertFunction I prime degree (by decide)
    (nondegenerateSpaceCurve_hilbertOne I spans) t

theorem nondegenerateSpaceCurve_degreeLower [IsAlgClosed k] (I : Ideal (Poly k 4)) {δ : ℕ}
    (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 δ) (spans : ∀ L∈I,L.IsHomogeneous 1 → L=0) :
    3≤δ := by
  have rank := nondegenerateSpaceCurve_hilbertOne I spans
  have infinite := projectivePoints_infinite_of_hilbertOne I prime (by omega)
  have bound := integralCurve_hilbertUpper I prime degree infinite 1
  rw [rank,one_mul] at bound
  omega

/-- A spanning integral cubic curve has no geometric point with
projective tangent dimension at least two. A plane through that
point and two more would cut it in length at least four. -/
theorem nondegenerateSpaceCubic_tangentBound [IsAlgClosed k] (I : Ideal (Poly k 4))
    (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 3) (spans : ∀ F∈I,F.IsHomogeneous 1 → F=0)
    (p : Point k 4) (on : p∈idealPoints I) : finrank k (curveConeTangent I p.rep)≤2 := by
  classical
  by_contra! large
  have rank := nondegenerateSpaceCurve_hilbertOne I spans
  have infinite := projectivePoints_infinite_of_hilbertOne I prime (by omega)
  obtain ⟨E,finite,incl,inside,three⟩ := infinite.exists_superset_ncard_eq (s:={p})
    (Set.singleton_subset_iff.mpr on) (Set.finite_singleton _) (k:=3) (by simp)
  let S := finite.toFinset
  let x : S := ⟨p,finite.mem_toFinset.mpr (incl (Set.mem_singleton _))⟩
  have size : S.card=3 := (Set.ncard_eq_toFinset_card _ _).symm.trans three
  have singular (j : ({x} : Finset S)) : 3≤finrank k (curveConeTangent I j.val.val.rep) := by
    rw [Finset.mem_singleton.mp j.property]
    exact large
  have cap := curve_markedPoint_bezout I prime degree (r:=1) (by decide) S {x}
    (fun z ↦ inside (finite.mem_toFinset.mp z.property)) singular (by omega)
  simp [size] at cap

end DimensionGrowth
