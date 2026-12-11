/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProduct
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertSeries
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import TauCeti.Data.Finsupp.Weight

/-! The Hilbert series of a product of affine cones for the total grading.
A tensor of two standard monomials is homogeneous of the sum of their degrees.
Intersecting the resulting join with the linear diagonal gives the projective
Bézout inequality for mixed-dimensional intersections. -/

public noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth

private theorem hilbertFunction_gradedBasis {k ι : Type*} [Field k] {n : ℕ}
    (I : Ideal (Poly k n)) (hom : ∀ f ∈ I, ∀ t : ℕ, homogeneousComponent t f ∈ I)
    (b : Module.Basis ι k (Poly k n ⧸ I)) (weight : ι → ℕ)
    (lifts : ∀ i, ∃ f : Poly k n, f.IsHomogeneous (weight i) ∧ Ideal.Quotient.mk I f = b i)
    (t : ℕ) : hilbertFunction I t = Nat.card {i // weight i = t} := by
  classical
  let q := Ideal.Quotient.mkₐ k I
  let S := (homogeneousSubmodule (Fin n) k t).map q.toLinearMap
  let v : {i // weight i = t} → Poly k n ⧸ I := fun i ↦ b i.val
  let V := Submodule.span k (Set.range v)
  let proj := (I.restrictScalars k).liftQ (q.toLinearMap.comp (homogeneousComponent t))
    (show (I.restrictScalars k) ≤ LinearMap.ker _ from fun f hf ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hom f hf t))
  have on (i : ι) : proj (b i) = if t = weight i then b i else 0 := by
    obtain ⟨f,hf,rep⟩ := lifts i
    rw [← rep]
    change q (homogeneousComponent t f) = _
    rw [homogeneousComponent_of_mem hf]
    split_ifs <;> simp [q]
  have all : (⊤ : Submodule k (Poly k n ⧸ I)) ≤ V.comap proj := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change proj (b i) ∈ V
    rw [on i]
    split_ifs with h
    · exact Submodule.subset_span ⟨⟨i,h.symm⟩,rfl⟩
    · exact V.zero_mem
  have eq : S = V := by
    apply le_antisymm
    · rintro _ ⟨f,hf,rfl⟩
      have ht := all (Submodule.mem_top : q f ∈ ⊤)
      change q (homogeneousComponent t f) ∈ V at ht
      rwa [homogeneousComponent_eq_self hf] at ht
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨f,hf,he⟩ := lifts i.val
      exact ⟨f,i.property ▸ hf,he⟩
  change Module.finrank k S = _
  rw [eq]
  have ind : LinearIndependent k v := b.linearIndependent.comp _ Subtype.val_injective
  exact Module.finrank_eq_nat_card_basis (Module.Basis.span ind)

private abbrev stdIndex {k : Type*} [Field k] {n : ℕ} (P : Ideal (Poly k n)) :=
  ↥(MonomialOrder.degLex.standardMonomials P)

private def stdBasis {k : Type*} [Field k] {n : ℕ} (P : Ideal (Poly k n)) :
    Module.Basis (stdIndex P) k (coneRing P) :=
  (MonomialOrder.degLex.isGroebnerBasis_self P).basisQuotient fun _ _ nz ↦ MonomialOrder.degLex.isUnit_leadingCoeff.mpr nz

private theorem stdLift {k : Type*} [Field k] {n : ℕ} (P : Ideal (Poly k n)) (i : stdIndex P) :
    stdBasis P i = Ideal.Quotient.mk P (monomial i.val 1) :=
  MonomialOrder.IsGroebnerBasis.basisQuotient_apply ..

private abbrev stdDegree {k : Type*} [Field k] {n : ℕ} {P : Ideal (Poly k n)} (i : stdIndex P) :=
  i.val.degree

private theorem stdCount {k : Type*} [Field k] {n : ℕ} (P : Ideal (Poly k n))
    (hp : IsProjectiveIdeal P) (t : ℕ) : hilbertFunction P t = Nat.card {i : stdIndex P // stdDegree i = t} :=
  hilbertFunction_gradedBasis P hp.1 (stdBasis P) stdDegree
    (fun i ↦ ⟨monomial i.val 1,isHomogeneous_monomial 1 rfl,(stdLift P i).symm⟩) t

/-- Every total degree occurs as the disjoint union of the bidegrees on
the finite antidiagonal. Both cone vertices are retained in the grading. -/
theorem coneProduct_hilbertSeries {k : Type*} [Field k] [IsAlgClosed k] {n m : ℕ}
    {P : Ideal (Poly k n)} {Q : Ideal (Poly k m)} (hp : IsProjectiveIdeal P) (hq : IsProjectiveIdeal Q) :
    coneHilbertSeries (coneProductIdeal P Q) = coneHilbertSeries P * coneHilbertSeries Q := by
  classical
  let J := coneProductIdeal P Q
  let E : (coneRing P ⊗[k] coneRing Q) ≃ₗ[k] coneRing J := {
    toEquiv := (coneProductEquiv P Q).toEquiv
    map_add' := (coneProductEquiv P Q).map_add
    map_smul' := (coneProductEquiv P Q).map_smul' }
  let b : Module.Basis (stdIndex P × stdIndex Q) k (coneRing J) := ((stdBasis P).tensorProduct (stdBasis Q)).map E
  let w (u : stdIndex P × stdIndex Q) := stdDegree u.1 + stdDegree u.2
  have lifts (u : stdIndex P × stdIndex Q) : ∃ f : Poly k (n+m), f.IsHomogeneous (w u) ∧ Ideal.Quotient.mk J f = b u := by
    let f : Poly k n := monomial u.1.val 1
    let g : Poly k m := monomial u.2.val 1
    have hf : f.IsHomogeneous (stdDegree u.1) := isHomogeneous_monomial 1 rfl
    have hg : g.IsHomogeneous (stdDegree u.2) := isHomogeneous_monomial 1 rfl
    refine ⟨rename (Fin.castAdd m) f * rename (Fin.natAdd n) g,
      (hf.rename_isHomogeneous).mul hg.rename_isHomogeneous,?_⟩
    simp only [b,E,Module.Basis.map_apply,Module.Basis.tensorProduct_apply',stdLift]
    exact (coneProductEquiv_tmul P Q f g).symm
  have degreeFinite {l : ℕ} (H : Ideal (Poly k l)) (i : ℕ) : Finite {u : stdIndex H // stdDegree u = i} := by
    have := Finsupp.finite_degree_eq (σ := Fin l) i
    exact Finite.of_injective (fun u ↦ (⟨u.val.val,u.property⟩ : {a : Fin l →₀ ℕ // a.degree = i}))
      (fun _ _ he ↦ Subtype.ext (Subtype.ext (congrArg (fun z : {a : Fin l →₀ ℕ // a.degree = i} ↦ z.val) he)))
  ext t
  let F (p : ℕ × ℕ) := {u : stdIndex P // stdDegree u = p.1} × {v : stdIndex Q // stdDegree v = p.2}
  let D := (p : ↥(Finset.antidiagonal t)) × F p.val
  let split : {u // w u = t} ≃ D := {
    toFun := fun ⟨⟨u,v⟩,h⟩ ↦ ⟨⟨(stdDegree u,stdDegree v),Finset.mem_antidiagonal.mpr h⟩,⟨u,rfl⟩,⟨v,rfl⟩⟩
    invFun := fun ⟨p,u,v⟩ ↦ ⟨(u.val,v.val),(congrArg₂ (·+·) u.property v.property).trans (Finset.mem_antidiagonal.mp p.property)⟩
    left_inv := fun _ ↦ rfl
    right_inv := by rintro ⟨⟨⟨a,b'⟩,h⟩,⟨u,hu⟩,⟨v,hv⟩⟩; cases hu; cases hv; rfl }
  have (p : ℕ × ℕ) : Finite (F p) := by
    have := degreeFinite P p.1
    have := degreeFinite Q p.2
    infer_instance
  simp only [coneHilbertSeries,PowerSeries.coeff_mul,PowerSeries.coeff_mk]
  rw [hilbertFunction_gradedBasis J (coneProduct_projective hp hq).1 b w lifts t,Nat.card_congr split,Nat.card_sigma]
  rw [Finset.sum_coe_sort (Finset.antidiagonal t) (fun p ↦ Nat.card (F p)), Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  change ((Nat.card (F p)):ℚ) = _
  rw [show Nat.card (F p) = _ from Nat.card_prod _ _,stdCount P hp,stdCount Q hq,Nat.cast_mul]

/-- Projective Bézout over an algebraically closed field, with all nonempty
reduced components counted at their own dimension, including excess intersections. -/
theorem projectiveIntersection_degreeCover {k : Type*} [Field k] [IsAlgClosed k] {n d e a b : ℕ}
    {P Q : Ideal (Poly k n)} (hp : IsProjectiveIdeal P) (hq : IsProjectiveIdeal Q)
    (dp : DimDegree P d a) (dq : DimDegree Q e b) (ha : 0 < a) (hb : 0 < b) :
    projectiveDegreeCover (P ⊔ Q) (a*b) :=
  intersectionCover_of_product P Q (prime_degreeCover _ (coneProduct_projective hp hq)
    (dimDegree_of_productSeries dp dq ha hb (coneProduct_hilbertSeries hp hq)) (Nat.mul_pos ha hb))

/-- For every integral projective variety the conjugate intersection
estimate is uniform in the degree, with an explicit degree-squared factor. -/
theorem conjugateIntersection_uniformHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ), ∀ {δ : ℕ} (I : Ideal (Poly K n)) (d : ℕ), IsProjectiveIdeal I → DimDegree I d δ →
      conjugateIntersectionAt I d δ (C*(δ:ℝ)^2) := by
  obtain ⟨C,one,desc⟩ := conjugateIntersection_uniformOfDegreeCover K n
  refine ⟨C,one,fun {δ} I d hI degree ↦ desc δ I d hI degree ?_⟩
  dsimp only
  intro P hP Q hQ _
  obtain ⟨hp,a,leP,pa,dp⟩ := geometricComponent_degree I hI degree P hP
  obtain ⟨hq,b,leQ,pb,dq⟩ := geometricComponent_degree I hI degree Q hQ
  obtain ⟨pieces,budget,good,cover⟩ := projectiveIntersection_degreeCover hp hq dp dq pa pb
  exact ⟨pieces,budget.trans (by simpa [pow_two] using Nat.mul_le_mul leP leQ),good,cover⟩

/-- Descent for an arbitrary integral projective embedding over a fixed
number field. All rational points of a geometrically reducible variety lie in
a degree-bounded intersection, with uniform relative-height count. -/
theorem conjugateIntersection : Claim.conjugateIntersection := by
  intro K _ _ N δ
  obtain ⟨C,_,all⟩ := conjugateIntersection_uniformHeight K (N+1)
  exact ⟨_,all (δ:=δ)⟩

end DimensionGrowth
