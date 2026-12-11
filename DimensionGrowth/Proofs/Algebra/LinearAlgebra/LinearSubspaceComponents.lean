/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import Mathlib.Algebra.MvPolynomial.Funext

/-! Bounding the linear spaces of full dimension in a projective
section. Every such space contributes a positive degree to the same
Hilbert polynomial, even if the section is nonreduced. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Linear equations cut out a vector subspace over the original field. -/
theorem subspace_zeroLocus (U : Submodule k (Vec k n)) :
    zeroLocus k (vanishingIdeal k (U : Set (Vec k n))) = (U : Set (Vec k n)) := by
  apply Set.Subset.antisymm _ (zeroLocus_vanishingIdeal_le _)
  intro x hx
  rw [← coordinateAnnihilator_involutive U]
  apply (mem_coordinateAnnihilator _ _).mpr
  intro a ha
  let f := dotProductEquiv k (Fin n) a
  have mem : functionalPolynomial f ∈ vanishingIdeal k (U : Set (Vec k n)) := by
    intro y hy
    change eval y (functionalPolynomial f) = 0
    rw [eval_functionalPolynomial]
    exact (mem_coordinateAnnihilator _ _).mp ha y hy
  have eq : eval x (functionalPolynomial f) = 0 := hx _ mem
  rw [eval_functionalPolynomial] at eq
  exact (dotProduct_comm x a).trans eq

/-- A finite union of linear spaces is closed over its original coefficient
field. At a point outside the union, multiply one separating polynomial per space. -/
theorem finiteSubspaceUnion_algebraic (spaces : Finset (Submodule k (Vec k n)))
    {Z : Set (Vec k n)} (cover : ∀ x, x ∈ Z ↔ ∃ W ∈ spaces, x ∈ W) : algebraicSet Z := by
  classical
  refine Set.Subset.antisymm ?_ (zeroLocus_vanishingIdeal_le _)
  intro x hx
  by_contra outside
  have separate (W : ↥spaces) :
      ∃ P ∈ vanishingIdeal k (W.val : Set (Vec k n)), aeval x P ≠ 0 := by
    by_contra! all
    exact outside ((cover x).mpr ⟨W.val,W.property,(subspace_zeroLocus W.val).le all⟩)
  choose P mem nonzero using separate
  have vanish : (∏ W, P W) ∈ vanishingIdeal k Z := by
    intro y hy
    rw [map_prod]
    obtain ⟨W,hw,hyW⟩ := (cover y).mp hy
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨W,hw⟩ : ↥spaces)) (mem ⟨W,hw⟩ y hyW)
  have zero := hx _ vanish
  rw [map_prod] at zero
  exact (Finset.prod_ne_zero_iff.mpr (fun W _ ↦ nonzero W)) zero

theorem linearPullback_homogeneousComponent {r : ℕ} (L : Vec k r →ₗ[k] Vec k n) (g : Poly k n) (t : ℕ) :
    homogeneousComponent t (linearPullback L g) = linearPullback L (homogeneousComponent t g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial a c =>
    have hom := isHomogeneous_monomial c (rfl : a.degree = a.degree)
    rw [homogeneousComponent_of_mem (homogeneous_linearPullback L hom), homogeneousComponent_of_mem hom]
    split_ifs <;> simp
  | add f g hf hg => simp only [map_add, hf, hg]

theorem subspace_affineDim [Infinite k] (U : Submodule k (Vec k n)) :
    affineDim (U : Set (Vec k n)) = finrank k U := by
  have coords := spanCoordinates (U : Set (Vec k n))
  simp only [Submodule.span_eq] at coords
  obtain ⟨L, _, _, range, _, _, dim⟩ := coords
  have all : L ⁻¹' (U : Set (Vec k n)) = Set.univ := Set.eq_univ_of_forall fun x ↦
    range.le (LinearMap.mem_range_self L x)
  calc
    _ = (finrank k (Submodule.span k (U : Set (Vec k n))) : WithBot ℕ∞) := by
      simpa only [all, affineDim_univ] using dim.symm
    _ = _ := by rw [Submodule.span_eq]

/-- The ideal of a positive-rank subspace is a homogeneous projective
prime, and its Hilbert dimension is the vector dimension minus one. -/
theorem subspaceIdeal_dimension [Infinite k] (U : Submodule k (Vec k n)) {d : ℕ} (rank : finrank k U = d+1) :
    let I : Ideal (Poly k n) := vanishingIdeal k (U : Set (Vec k n))
    IsProjectiveIdeal I ∧ ∃ δ > 0, DimDegree I d δ := by
  classical
  let I : Ideal (Poly k n) := vanishingIdeal k (U : Set (Vec k n))
  have coords := spanCoordinates (U : Set (Vec k n))
  simp only [Submodule.span_eq] at coords
  obtain ⟨L, _, _, range, _⟩ := coords
  have test (g : Poly k n) : g ∈ I ↔ linearPullback L g = 0 := by
    constructor
    · intro h
      exact MvPolynomial.funext fun x ↦ (eval_linearPullback L x g).trans
        ((h _ (range.le (LinearMap.mem_range_self L x))).trans (map_zero _).symm)
    · intro h x hx
      obtain ⟨y, rfl⟩ := (show x ∈ LinearMap.range L from range.ge hx)
      change eval (L y) g = 0
      rw [← eval_linearPullback, h, map_zero]
  have eq : I = RingHom.ker (linearPullback L).toRingHom := Ideal.ext fun g ↦ test g
  have pr : I.IsPrime := eq ▸ RingHom.ker_isPrime _
  obtain ⟨x, hx, nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank k U by omega))
  obtain ⟨j, nj⟩ := Function.ne_iff.mp nx
  have projective : IsProjectiveIdeal I := by
    refine ⟨fun g hg t ↦ (test _).mpr ?_, pr, j, fun h ↦ nj (by simpa using h x hx)⟩
    rw [← linearPullback_homogeneousComponent, (test _).mp hg, map_zero]
  obtain ⟨d', δ, pos, degree⟩ := projectiveIdeal_has_dimDegree I projective
  have dim := (subspace_affineDim U).symm
  rw [rank, affineDim, coneDimension_of_dimDegree I projective degree] at dim
  have eqd : d+1 = d'+1 := by exact_mod_cast dim
  exact ⟨projective, δ, pos, Nat.succ.inj eqd ▸ degree⟩

/-- The degree of the top-dimensional part bounds the number of
distinct projective d-spaces it contains. This also holds over any
infinite field on which the counted subspaces are defined. -/
theorem linearComponents_count [Infinite k] (I : Ideal (Poly k n)) {d δ : ℕ} (degree : DimDegree I d δ) :
    let S := {U : Submodule k (Vec k n) | finrank k U = d+1 ∧ I ≤ vanishingIdeal k (U : Set (Vec k n))}
    S.Finite ∧ S.ncard ≤ δ := by
  classical
  let S := {U : Submodule k (Vec k n) | finrank k U = d+1 ∧ I ≤ vanishingIdeal k (U : Set (Vec k n))}
  have bound (T : Set (Submodule k (Vec k n))) (sub : T ⊆ S) (fin : T.Finite) : T.ncard ≤ δ := by
    let _ := fin.fintype
    let P (u : T) : Ideal (Poly k n) := vanishingIdeal k (u.val : Set (Vec k n))
    have props (u : T) := subspaceIdeal_dimension u.val (sub u.property).1
    choose e ep deg using fun u : T ↦ (props u).2
    have total := componentDegree_sum_le I degree P (fun u ↦ (sub u.property).2)
      (fun u ↦ (props u).1) (fun u v ne le ↦ ?_) e deg
    · calc
        T.ncard = ∑ _u : T, (1:ℕ) := by simp
        _ ≤ ∑ u, e u := Finset.sum_le_sum fun u _ ↦ ep u
        _ ≤ _ := total
    · have incl := zeroLocus_anti_mono (K := k) le
      change zeroLocus k (vanishingIdeal k (v.val : Set (Vec k n))) ⊆ zeroLocus k (vanishingIdeal k (u.val : Set (Vec k n))) at incl
      rw [subspace_zeroLocus, subspace_zeroLocus] at incl
      apply ne (Subtype.ext (Submodule.eq_of_le_of_finrank_le incl ?_).symm)
      rw [(sub v.property).1, (sub u.property).1]
  have fin : S.Finite := by
    by_contra infinite
    obtain ⟨T, sub, finite, card⟩ := Set.Infinite.exists_subset_ncard_eq infinite (δ+1)
    have := bound T sub finite
    omega
  exact ⟨fin, bound S Set.Subset.rfl fin⟩

end DimensionGrowth
