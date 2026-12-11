/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import Mathlib.RingTheory.Nakayama

/-! Lifting the cut at infinity one graded piece at a time. -/

public noncomputable section
open MvPolynomial IsLocalRing
namespace DimensionGrowth

/-- If the coordinate powers lie in an ideal, it contains every sufficiently
high homogeneous piece. No reducedness is required. -/
theorem highPieces_of_coordinatePowers {k : Type*} [Field k] {n : ℕ} (J : Ideal (Poly k n))
    (h : ∀ i, ∃ d : ℕ, X i ^ d ∈ J) :
    ∃ D : ℕ, ∀ t ≥ D, ∀ f : Poly k n, f.IsHomogeneous t → f ∈ J := by
  classical
  choose d hd using h
  refine ⟨(∑ i, d i)+1, ?_⟩
  intro t ht f hf
  rw [f.as_sum]
  apply J.sum_mem
  intro a ha
  obtain ⟨i, hi⟩ : ∃ i, d i ≤ a i := by
    by_contra! hn
    have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (hn i).le
    have he : t = ∑ i, a i := (hf.degree_eq_sum_deg_support ha).trans
      (Finsupp.degree_eq_sum a)
    omega
  have hsingle : Finsupp.single i (d i) ≤ a := Finsupp.single_le_iff.mpr hi
  have eq : monomial a (f.coeff a) = X i ^ d i * monomial (a - Finsupp.single i (d i)) (f.coeff a) := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hsingle]
  rw [eq]
  exact J.mul_mem_right _ (hd i)

/-- Nakayama applied inside a single finite homogeneous piece. If reduction
of an integral ideal contains the degree-t piece, taking degree-t parts of
lifts suffices to recover that whole piece over the local base. -/
theorem homogeneousPiece_lift {R k : Type*} [CommRing R] [IsLocalRing R] [Field k] {n : ℕ}
    (red : R →+* k) (surj : Function.Surjective red) (hk : RingHom.ker red = maximalIdeal R)
    (J : Ideal (Poly R n)) (t : ℕ)
    (hpart : ∀ f ∈ J, homogeneousComponent t f ∈ J)
    (h : ∀ f : Poly k n, f.IsHomogeneous t → f ∈ J.map (map red)) :
    ∀ f : Poly R n, f.IsHomogeneous t → f ∈ J := by
  classical
  let V := homogeneousSubmodule (Fin n) R t
  let W := J.restrictScalars R
  change V ≤ W
  apply Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal R) (homogeneousSubmodule_fg ..)
    (ringJacobson_eq_maximalIdeal R).symm.le
  intro f hf
  change f.IsHomogeneous t at hf
  obtain ⟨g, hg, he⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective red surj)).mp
    (h (map red f) (hf.map red))
  let gₜ := homogeneousComponent t g
  let E := f-gₜ
  have hE : E.IsHomogeneous t := hf.sub (homogeneousComponent_isHomogeneous t g)
  have hz : map red E = 0 := by
    rw [show map red E = map red f - map red gₜ from map_sub ..,
      boundary_map_homogeneousComponent, he, homogeneousComponent_eq_self (hf.map red), sub_self]
  have hrem : E ∈ maximalIdeal R • V := by
    rw [E.as_sum]
    apply Submodule.sum_mem
    intro a ha
    have hcoef : E.coeff a ∈ maximalIdeal R := by
      rw [← hk, RingHom.mem_ker, ← coeff_map, hz]
      simp
    have hmon : monomial a (1:R) ∈ V :=
      isHomogeneous_monomial _ (hE.degree_eq_sum_deg_support ha).symm
    simpa only [smul_monomial, smul_eq_mul, mul_one] using Submodule.smul_mem_smul hcoef hmon
  exact Submodule.mem_sup.mpr ⟨gₜ, hpart g hg, E, hrem, by dsimp [E]; abel⟩

/-- The two homogeneous cutting equations generate the high pieces of the
model modulo its defining ideal. The degrees of both multipliers descend. -/
theorem boundary_highPieces_generated {R k : Type*} [CommRing R] [IsLocalRing R] [Field k]
    {n : ℕ} (red : R →+* k) (surj : Function.Surjective red)
    (hk : RingHom.ker red = maximalIdeal R) (I : Ideal (Poly R n))
    (hI : ∀ f ∈ I, ∀ t, homogeneousComponent t f ∈ I)
    (x H : Poly R n) {m : ℕ} (hx : x.IsHomogeneous 1) (hH : H.IsHomogeneous m)
    (hcut : ∀ i : Fin n, ∃ d : ℕ, X i ^ d ∈ (I ⊔ Ideal.span {x,H}).map (map red)) :
    ∃ D : ℕ, ∀ t ≥ D, ∀ f : Poly R n, f.IsHomogeneous t →
      ∃ a b : Poly R n, a.IsHomogeneous (t-1) ∧ b.IsHomogeneous (t-m) ∧ f - (a*x+b*H) ∈ I := by
  let J := I ⊔ Ideal.span {x,H}
  obtain ⟨D, hD⟩ := highPieces_of_coordinatePowers (J.map (map red)) hcut
  refine ⟨max D (m+1), ?_⟩
  intro t ht f hf
  have hmax := max_le_iff.mp ht
  have split (g : Poly R n) (hg : g ∈ J) : ∃ u ∈ I, ∃ a b : Poly R n,
      homogeneousComponent t g = homogeneousComponent t u +
        (homogeneousComponent (t-1) a * x + homogeneousComponent (t-m) b * H) := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hg
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hv
    refine ⟨u, hu, a, b, ?_⟩
    simp only [map_add]
    rw [show homogeneousComponent t (a*x) = _ from
      weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hx (by omega : 1 ≤ t),
      show homogeneousComponent t (b*H) = _ from
      weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hH (by omega : m ≤ t)]
    rfl
  have all (g : Poly R n) (hg : g ∈ J) : homogeneousComponent t g ∈ J := by
    obtain ⟨u, hu, a, b, he⟩ := split g hg
    rw [he]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (hI _ hu _)) (Ideal.mem_sup_right
      (Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩))
  obtain ⟨u, hu, a, b, he⟩ := split f
    (homogeneousPiece_lift red surj hk J t all (hD t hmax.1) f hf)
  rw [homogeneousComponent_eq_self hf] at he
  refine ⟨_, _, homogeneousComponent_isHomogeneous _ a, homogeneousComponent_isHomogeneous _ b, ?_⟩
  rw [he, add_sub_cancel_right]
  exact hI _ hu _

/-- Descent of both multipliers in degree makes the whole affine cone
coordinate ring finite over the algebra of the two cutting forms. -/
theorem boundaryProjection_finite {R T A : Type*} [CommRing R] [CommRing T] [CommRing A]
    [Algebra R T] [Algebra T A] [Algebra R A] [IsScalarTower R T A] {n : ℕ}
    (q : Poly R n →ₐ[R] A) (surj : Function.Surjective q) (x H : Poly R n)
    (u v : T) (hx : q x = algebraMap T A u) (hH : q H = algebraMap T A v)
    {m D : ℕ} (hm : 0 < m) (high : ∀ t ≥ D, ∀ f : Poly R n, f.IsHomogeneous t →
      ∃ a b : Poly R n, a.IsHomogeneous (t-1) ∧ b.IsHomogeneous (t-m) ∧ q f = q (a*x+b*H)) :
    Module.Finite T A := by
  let V := restrictTotalDegree (Fin n) R D
  let W := Submodule.span T (V.map q.toLinearMap : Set A)
  have fg : W.FG := ((Module.Finite.iff_fg.mp (inferInstance : Module.Finite R V)).map q.toLinearMap).span
  have pieces (t : ℕ) (f : Poly R n) (hf : f.IsHomogeneous t) : q f ∈ W := by
    induction t using Nat.strong_induction_on generalizing f with
    | ind t ih =>
      by_cases ht : t ≤ D
      · exact Submodule.subset_span ⟨f, (mem_restrictTotalDegree _ _ _).mpr
          (hf.totalDegree_le.trans ht), rfl⟩
      obtain ⟨a,b,ha,hb,he⟩ := high t (by omega) f hf
      rw [he, map_add, map_mul, map_mul, hx, hH, mul_comm (q a), mul_comm (q b),
        ← Algebra.smul_def, ← Algebra.smul_def]
      exact W.add_mem (W.smul_mem u (ih _ (by omega) a ha)) (W.smul_mem v (ih _ (by omega) b hb))
  have htop : W = ⊤ := top_unique (by
    intro a _
    obtain ⟨f, rfl⟩ := surj a
    rw [← sum_homogeneousComponent f, map_sum]
    exact W.sum_mem (fun t _ ↦ pieces _ _ (homogeneousComponent_isHomogeneous t f)))
  exact ⟨htop ▸ fg⟩

end DimensionGrowth
