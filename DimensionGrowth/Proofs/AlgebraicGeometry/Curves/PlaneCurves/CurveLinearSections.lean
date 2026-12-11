/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.ZeroDimensional
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.PlaneIntersection
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.LinearSections
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Set.Card

/-! Over an arbitrary field, a proper hyperplane section of an integral
projective curve contains at most its degree many rational points. This
also bounds the span of the rational points even if the curve is not
geometrically integral. -/

public noncomputable section
open Module MvPolynomial Submodule
namespace DimensionGrowth

/-- The degree bounds all the rational points of a zero-dimensional
projective scheme, allowing a nonprime, nonreduced ideal. -/
theorem zeroDimensional_pointCount {k : Type*} [Field k] {n δ : ℕ} (I : Ideal (Poly k n))
    (deg : DimDegree I 0 δ) : (idealPoints I).Finite ∧ (idealPoints I).ncard ≤ δ := by
  classical
  obtain ⟨T, stable⟩ := eventually_constant_hilbert deg
  have card (S : Finset (Point k n)) (inside : (S : Set _) ⊆ idealPoints I) : S.card ≤ δ := by
    let t := max T S.card
    let π := Ideal.Quotient.mkₐ k I
    let V := (homogeneousSubmodule (Fin n) k t).map π.toLinearMap
    let ev (q : S) := Ideal.Quotient.liftₐ I (aeval q.val.rep : Poly k n →ₐ[k] k)
      (fun f hf ↦ (inside q.property) _ hf)
    let evals := LinearMap.pi (fun q : S ↦ (ev q).toLinearMap.comp V.subtype)
    choose p hom nz van using fun q : S ↦ homogeneous_projective_separator S t (le_max_right ..) q
    let z (q : S) : V := ⟨π (p q), p q, (hom q), rfl⟩
    have value (x y : S) : evals (z x) y = eval y.val.rep (p x) := rfl
    have onto : Function.Surjective evals := by
      intro g
      refine ⟨∑ x, (g x / eval x.val.rep (p x)) • z x, funext fun y ↦ ?_⟩
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, value]
      rw [Finset.sum_eq_single y (fun x _ h ↦ by rw [van x y h.symm, mul_zero]) (by simp), div_mul_cancel₀ _ (nz y)]
    have : Module.Finite k V := Module.Finite.map _ _
    have h := LinearMap.finrank_le_finrank_of_surjective onto
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    exact h.trans_eq (stable t (le_max_left ..))
  have fin : (idealPoints I).Finite := by
    by_contra infinite
    obtain ⟨S, incl, size⟩ := Set.Infinite.exists_subset_card_eq infinite (δ+1)
    have := card S incl
    omega
  exact ⟨fin, (Set.ncard_eq_toFinset_card _ fin).trans_le (card fin.toFinset (by simp))⟩

/-- A proper degree-r section of a degree-δ integral curve has at
most rδ rational points, including when the section has multiplicities. -/
theorem curve_proper_form_cut {k : Type*} [Field k] {n δ r : ℕ} (P : Ideal (Poly k n))
    (prime : IsProjectiveIdeal P) (degree : DimDegree P 1 δ) (l : Poly k n) (hom : l.IsHomogeneous r)
    (pos : 0 < r) (proper : l ∉ P) :
    (idealPoints P ∩ hypersurface l).Finite ∧ (idealPoints P ∩ hypersurface l).ncard ≤ r*δ := by
  let J := P ⊔ Ideal.span {l}
  have eq : idealPoints J = idealPoints P ∩ hypersurface l := by
    ext q; exact mem_zeroLocus_principalSection P l q.rep
  exact eq ▸ zeroDimensional_pointCount J (section_dimDegree (d := 0) P prime degree hom proper pos)

/-- Any linear form which vanishes at more than δ distinct rational
points of a degree-δ integral curve belongs to its homogeneous ideal. -/
theorem curve_proper_linear_cut {k : Type*} [Field k] {n δ : ℕ} (P : Ideal (Poly k n))
    (prime : IsProjectiveIdeal P) (degree : DimDegree P 1 δ) (l : Poly k n) (linear : l.IsHomogeneous 1)
    (proper : l ∉ P) : (idealPoints P ∩ hypersurface l).Finite ∧ (idealPoints P ∩ hypersurface l).ncard ≤ δ := by
  simpa only [one_mul] using curve_proper_form_cut P prime degree l linear (by decide) proper

/-- The rational points of an integral curve of degree δ span at most
δ+1 vector directions, including when the curve has few rational points. -/
theorem curve_rationalSpan_rank {k : Type} [Field k] {n δ : ℕ} (P : Ideal (Poly k n))
    (prime : IsProjectiveIdeal P) (degree : DimDegree P 1 δ) :
    finrank k (Submodule.span k (Projectivization.rep '' idealPoints P)) ≤ δ+1 := by
  classical
  let S := Projectivization.rep '' idealPoints P
  obtain ⟨A, inside, card, _, independent⟩ := exists_finset_span_eq_linearIndepOn k S
  rw [← card]
  rcases A.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  let V := A.erase x
  let U := Submodule.span k (V : Set (Vec k n))
  have sub : V ⊆ A := Finset.erase_subset _ _
  have outside : x ∉ U := by
    simpa [U,V,Finset.coe_erase] using (linearIndepOn_iff_notMem_span.mp independent x hx)
  obtain ⟨f, fx, ker⟩ := U.exists_dual_map_eq_bot_of_notMem outside inferInstance
  let L := functionalPolynomial f
  have val (z) (hz : z ∈ V) : eval z L = 0 := by
    rw [show L = functionalPolynomial f from rfl,eval_functionalPolynomial]
    exact (Submodule.mem_bot k).mp (ker ▸ (show f z ∈ U.map f from ⟨z,Submodule.subset_span hz,rfl⟩))
  obtain ⟨q, hq, eq⟩ := inside hx
  have proper : L ∉ P := fun h ↦ fx ((eval_functionalPolynomial f x).symm.trans (eq ▸ hq L h))
  obtain ⟨finite, bound⟩ := curve_proper_linear_cut P prime degree L (functionalPolynomial_hom f) proper
  choose point mem rep using fun z : V ↦ inside (sub z.property)
  let lift (z : V) : ↥(idealPoints P ∩ hypersurface L) :=
    ⟨point z, mem z, show eval (point z).rep L = 0 from (rep z).symm ▸ val z z.property⟩
  have inj : Function.Injective lift := fun z w h ↦ Subtype.ext (((rep z).symm.trans
    (congrArg Projectivization.rep (congrArg Subtype.val h))).trans (rep w))
  let _ := finite.fintype
  have count := Nat.card_le_card_of_injective lift inj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at count
  have minus : V.card+1 = A.card := Finset.card_erase_add_one hx
  omega

end DimensionGrowth
