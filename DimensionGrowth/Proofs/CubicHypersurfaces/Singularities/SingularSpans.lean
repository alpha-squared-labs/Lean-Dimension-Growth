/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
public import DimensionGrowth.Statements.Reductions
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The possible linear spans of a maximum-dimensional singular component
of a cubic of singular codimension three (the dimension-growth proof). -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private theorem closed_linear_preimage {k : Type*} [Field k] {n m : ℕ}
    {S : Set (Vec k n)} (closed : algebraicSet S) (L : Vec k m →ₗ[k] Vec k n) :
    algebraicSet (L ⁻¹' S) := by
  apply Set.Subset.antisymm _ (zeroLocus_vanishingIdeal_le _)
  intro x hx
  change L x ∈ S
  rw [← closed]
  intro g hg
  have h : linearPullback L g ∈ vanishingIdeal k (L ⁻¹' S) := fun v hv ↦
    (eval_linearPullback L v g).trans (hg _ hv)
  exact (eval_linearPullback L x g).symm.trans (hx _ h)

theorem prime_linear_preimage {k : Type*} [Field k] {n m : ℕ}
    {S : Set (Vec k n)} (prime : (vanishingIdeal k S).IsPrime)
    {L : Vec k m →ₗ[k] Vec k n} {J : Vec k n →ₗ[k] Vec k m}
    (inv : ∀ x, J (L x) = x) (im : L '' (L ⁻¹' S) = S) : (vanishingIdeal k (L ⁻¹' S)).IsPrime := by
  have eq : vanishingIdeal k (L ⁻¹' S) = (vanishingIdeal k S).comap (linearPullback J).toRingHom := by
    ext g
    constructor
    · intro hg x hx
      obtain ⟨v,hv,rfl⟩ := im ▸ hx
      change eval (L v) (linearPullback J g) = 0
      rw [eval_linearPullback, inv]
      exact hg _ hv
    · intro hg x hx
      have h := (show linearPullback J g ∈ vanishingIdeal k S from hg) (L x) hx
      change eval (L x) (linearPullback J g) = 0 at h
      rwa [eval_linearPullback, inv] at h
  rw [eq]
  exact prime.comap _

/-- A cone spanning its ambient vector space satisfies no nonzero affine
linear equation. -/
private theorem no_linear_equation {k : Type*} [Field k] {n : ℕ} {S : Set (Vec k n)}
    (h0 : 0 ∈ S) (span : Submodule.span k S = ⊤) (g : Poly k n) (hd : g.totalDegree = 1)
    (hg : g ∈ vanishingIdeal k S) : False := by
  classical
  obtain ⟨v,hv,eq⟩ := affine_linear_of_degree_one g hd
  have hconst := hg 0 h0
  change eval 0 g = 0 at hconst
  rw [eval_zero] at hconst
  change g.coeff 0 = 0 at hconst
  let l : Vec k n →ₗ[k] k := ∑ i, v i • LinearMap.proj i
  have ev (x : Vec k n) : eval x g = l x := by
    conv_lhs => rw [eq]
    simp [l, hconst, linForm]
  have ker : Submodule.span k S ≤ l.ker := Submodule.span_le.mpr fun x hx ↦
    (ev x).symm.trans (hg x hx)
  apply hv
  funext i
  have hi : l (Pi.single i 1) = 0 := ker (span ▸ Submodule.mem_top)
  simpa [l, Pi.single_apply] using hi

/-- A spanning irreducible cone of codimension one on which a nonzero
quadric vanishes is cut out by that quadric. -/
theorem spanningCone_quadricDivisibility {k : Type*} [Field k] {n d : ℕ} (S : Set (Vec k n))
    (h0 : 0 ∈ S) (prime : (vanishingIdeal k S).IsPrime)
    (span : Submodule.span k S = ⊤) (dim : affineDim S = d) (codim : d+1 = n)
    (q : Poly k n) (hq : q.IsHomogeneous 2) (hn : q ≠ 0) (hz : q ∈ vanishingIdeal k S) :
    Irreducible q ∧ ∀ g ∈ vanishingIdeal k S, q ∣ g := by
  have qirr : Irreducible q := by
    refine ⟨fun hu ↦ prime.ne_top ((vanishingIdeal k S).eq_top_of_isUnit_mem hz hu), ?_⟩
    intro a b he
    by_contra! h
    have hab : a ≠ 0 ∧ b ≠ 0 := ⟨fun ha ↦ hn (by rw [he,ha,zero_mul]),
      fun hb ↦ hn (by rw [he,hb,mul_zero])⟩
    have pos (p : Poly k n) (hp : p ≠ 0) (hu : ¬IsUnit p) : 0 < p.totalDegree := by
      by_contra! hle
      have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hle)
      have hc : p.coeff 0 ≠ 0 := fun hc ↦ hp (by rw [heq, hc, map_zero])
      exact hu (heq ▸ (isUnit_iff_ne_zero.mpr hc).map (C : k →+* Poly k n))
    have hsum : a.totalDegree+b.totalDegree = 2 := by
      rw [← totalDegree_mul_of_isDomain hab.1 hab.2, ← he]
      exact hq.totalDegree hn
    have ha := pos a hab.1 h.1
    have hb := pos b hab.2 h.2
    exact (prime.mem_or_mem (he ▸ hz)).elim
      (no_linear_equation h0 span a (by omega)) (no_linear_equation h0 span b (by omega))
  refine ⟨qirr,?_⟩
  intro g hg
  by_contra h
  obtain ⟨v,hv,hr⟩ := properIntersection_dimension q g qirr h S ⟨0,h0⟩ hz hg
  rw [dim] at hv
  have : d = v := by exact_mod_cast hv
  omega

theorem spanningCone_quadric {k : Type*} [Field k] {n d : ℕ} (S : Set (Vec k n))
    (h0 : 0 ∈ S) (closed : algebraicSet S) (prime : (vanishingIdeal k S).IsPrime)
    (span : Submodule.span k S = ⊤) (dim : affineDim S = d) (codim : d+1 = n)
    (q : Poly k n) (hq : q.IsHomogeneous 2) (hn : q ≠ 0) (hz : q ∈ vanishingIdeal k S) :
    S = {x | eval x q = 0} := by
  have divides := (spanningCone_quadricDivisibility S h0 prime span dim codim q hq hn hz).2
  ext x
  refine ⟨fun hx ↦ hz x hx, fun hx ↦ ?_⟩
  rw [← closed]
  intro g hg
  obtain ⟨u,rfl⟩ := divides g hg
  change eval x (q*u) = 0
  rw [map_mul, hx, zero_mul]

private theorem fullDimensional_closed {k : Type*} [Field k] {n : ℕ} (S : Set (Vec k n))
    (closed : algebraicSet S) (hd : affineDim S = n) : S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  rw [← closed]
  intro g hg
  by_contra h
  have hn : g ≠ 0 := fun hzero ↦ h (hzero ▸ map_zero _)
  have hdim := dimension_drop_of_equation S g hn hg
  rw [hd] at hdim
  have : n+1 ≤ n := by exact_mod_cast hdim
  omega

/-- A component of maximal dimension lies in a linear span of at least
that dimension. This is the dimension bound also used in the cubic sevenfold classification. -/
theorem exists_spanCase_of_singularCodim {K : Type} [Field K] {n c : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) (cod : singularCodim F c) :
    ∃ j ≤ c+1, spanCase F j := by
  let k := Alg K
  obtain ⟨d,hd,hn⟩ := cod
  obtain ⟨S,hS⟩ := cubic_maxSingularComponent (geometric F) (hom.map _)
  let U := Submodule.span k S
  let s := Module.finrank k U
  obtain ⟨L,_,_,_,_,_,dim⟩ := spanCoordinates S
  have le : d ≤ s := by
    have h := affineDim_mono (Set.subset_univ (L ⁻¹' S))
    rw [dim,hS.2.2.2,hd,affineDim_univ] at h
    exact_mod_cast h
  have hsn : s ≤ n := U.finrank_le.trans_eq (Module.finrank_fin_fun (R := k))
  exact ⟨n-s,by omega,S,hS,by change s+(n-s)=n; omega⟩

/-- A closed subset of the same dimension as its linear span fills the span. -/
theorem algebraicSet_eq_span_of_dim {k : Type*} [Field k] {n : ℕ} {S : Set (Vec k n)}
    (closed : algebraicSet S) (dimension : affineDim S = Module.finrank k (Submodule.span k S)) :
    S = (Submodule.span k S : Set _) := by
  obtain ⟨L,_,_,rangeL,image,_,dim⟩ := spanCoordinates S
  have he := fullDimensional_closed _ (closed_linear_preimage closed L) (dim.trans dimension)
  calc S = L '' (L ⁻¹' S) := image.symm
    _ = Set.range L := by rw [he,Set.image_univ]
    _ = (Submodule.span k S : Set _) := congrArg SetLike.coe rangeL

theorem cubicPossibleSpans : Claim.possibleSpans := by
  classical
  intro K _ _ n F _ _ hF hc
  refine ⟨exists_spanCase_of_singularCodim hF.1 hc,?_⟩
  let k := Alg K
  let G := geometric F
  have cubic : G.IsHomogeneous 3 := hF.1.map _
  obtain ⟨d,hd,hn⟩ := hc
  constructor
  · rintro ⟨S,hS,hr⟩
    let U := Submodule.span k S
    let s := Module.finrank k U
    have hsd : d+1 = s := by change s+3=n at hr; omega
    obtain ⟨L,J,inv,rangeL,image,span,dim⟩ := spanCoordinates S
    let T := L ⁻¹' S
    have dimT : affineDim T = d := dim.trans (hS.2.2.2.trans hd)
    have h0S : 0 ∈ S := by
      by_contra h
      have empty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        h (by simpa using hS.1.2 0 x hx)
      exact hS.2.1.ne_top (empty ▸ vanishingIdeal_empty)
    have h0 : 0 ∈ T := by simpa [T] using h0S
    obtain ⟨y,hy⟩ : ∃ y, L y ∉ singularCone G := by
      by_contra! hall
      have h := linearImage_dimension_le (singularCone G) Set.univ L J (fun x _ ↦ hall x)
        (fun x _ ↦ inv x)
      rw [affineDim_univ,hd] at h
      have : s ≤ d := by exact_mod_cast h
      omega
    obtain ⟨i,hi⟩ : ∃ i, eval (L y) (pderiv i G) ≠ 0 := by
      by_contra! all
      apply hy
      refine ⟨?_,all⟩
      have he := congrArg (eval (L y)) cubic.sum_X_mul_pderiv
      simp only [map_sum, map_mul, all, mul_zero, Finset.sum_const_zero,
        nsmul_eq_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
    let q := pderiv i G
    have qh : q.IsHomogeneous 2 := cubic.pderiv
    have eq := spanningCone_quadric T h0 (closed_linear_preimage hS.1.1 L)
      (prime_linear_preimage hS.2.1 inv image) span dimT hsd (linearPullback L q)
      (homogeneous_linearPullback L qh)
      (fun h ↦ hi ((eval_linearPullback L y q).symm.trans (h ▸ map_zero _)))
      (fun z hz ↦ (eval_linearPullback L z q).trans ((hS.2.2.1 hz).2 i))
    refine ⟨S,hS,hr,q,qh,?_,?_⟩
    · intro he
      apply hi
      have mem : L y ∈ S := he.symm.subset (rangeL.le (LinearMap.mem_range_self L y))
      exact (hS.2.2.1 mem).2 i
    · ext v
      refine ⟨fun hv ↦ ⟨Submodule.subset_span hv,(hS.2.2.1 hv).2 i⟩, ?_⟩
      rintro ⟨hu,hv⟩
      obtain ⟨x,rfl⟩ := (show v ∈ LinearMap.range L by rwa [rangeL])
      change x ∈ T
      rw [eq]
      exact (eval_linearPullback L x q).trans hv
  · intro S hS hr
    apply algebraicSet_eq_span_of_dim hS.1.1
    rw [hS.2.2.2,hd,show Module.finrank (Alg K) (Submodule.span (Alg K) S) = d by omega]

end DimensionGrowth
