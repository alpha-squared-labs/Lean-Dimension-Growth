/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularComponentCover
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A uniform count for positive-dimensional maximal singular components
of a cubic. The degree budget accounts separately for the cubic and its
first partials and therefore also applies in characteristic three. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ}

private theorem cover_length {α : Type} (l : List α) (d : α → ℕ)
    (pos : ∀ t∈l,0<d t) : l.length≤(l.map d).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have step := ih (fun t ht ↦ pos t (List.mem_cons_of_mem _ ht))
    have first := pos a List.mem_cons_self
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- Each positive-dimensional component of maximal dimension is an
entire member of the bounded projective degree cover. -/
theorem projectiveDegreeCover.maxSingularComponents {J : Ideal (Poly k n)} {b : ℕ} (covered : projectiveDegreeCover J b)
    {F : Poly k n} (locus : zeroLocus k J=singularCone F) (dim : affineDim (singularCone F)=r) (pos : 0<r) :
    {C | maxSingularComponent F C}.Finite ∧ {C | maxSingularComponent F C}.ncard≤b := by
  classical
  obtain ⟨l,total,info,cover⟩ := covered
  let P (i : Fin l.length) := (l.get i).1
  let Z (i : Fin l.length) := zeroLocus k (P i)
  have classified (C : Set (Vec k n)) (hc : maxSingularComponent F C) : ∃ i,C=Z i := by
    have dimC := hc.2.2.2.trans dim
    have outside : ¬C⊆{0} := by
      intro sub
      have small := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (d:=0) (dimAtMost_zero_of_finite (Set.finite_singleton _)))
      rw [dimC] at small
      have le : r≤0 := by exact_mod_cast small
      omega
    obtain ⟨p,hp,np⟩ := Set.not_subset.mp outside
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show p≠0 from np)
    have nj : X j∉vanishingIdeal k C := fun hin ↦ hj (by simpa using hin p hp)
    have someMember : ∃ i,P i≤vanishingIdeal k C := by
      by_contra! none
      choose g mem away using fun i ↦ not_le_iff_exists_mem_notMem.mp (none i)
      have product : X j * ∏ i,g i∈vanishingIdeal k C := by
        intro x hx
        change eval x (X j * ∏ i,g i)=0
        by_cases nx : x=0
        · simp [nx]
        obtain ⟨t,ht,on⟩ := (cover x nx).mp (locus.ge (hc.2.2.1 hx))
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
        rw [map_mul,map_prod,Finset.prod_eq_zero (Finset.mem_univ i) (show eval x (g i)=0 from on _ (mem i)),mul_zero]
      obtain ⟨i,_,hi⟩ := hc.2.1.prod_mem_iff.mp ((hc.2.1.mem_or_mem product).resolve_left nj)
      exact away i hi
    obtain ⟨i,contained⟩ := someMember
    obtain ⟨below,prime,_,_⟩ := info _ (l.get_mem i)
    have inside : C⊆Z i := fun x hx g hg ↦ contained hg x hx
    have radical : vanishingIdeal k (Z i)=P i := (vanishingIdeal_zeroLocus_eq_radical (K:=k) _).trans prime.2.1.radical
    have dimZ := (affineDim_mono ((zeroLocus_anti_mono (K:=k) below).trans locus.le)).trans_eq dim
    exact ⟨i,closedSet_eq_of_topDimension inside hc.1.1 (radical ▸ prime.2.1) dimC dimZ⟩
  have sub : {C | maxSingularComponent F C}⊆Set.range Z := fun C h ↦ (classified C h).imp fun i eq ↦ eq.symm
  have count := Set.ncard_le_ncard sub (Set.finite_range Z)
  have length := cover_length l (fun t ↦ t.2.2) (fun t ht ↦ (info t ht).2.2.1)
  have lim : (Set.range Z).ncard≤l.length := by
    simpa only [Nat.card_coe_set_eq,Nat.card_fin] using Nat.card_le_card_of_surjective (Set.rangeFactorization Z) Set.rangeFactorization_surjective
  exact ⟨(Set.finite_range Z).subset sub,count.trans (lim.trans (length.trans total))⟩

/-- A cubic in n original variables has at most 3·2ⁿ top-dimensional
singular components whenever its singular cone has positive dimension. -/
theorem cubic_maxSingularComponents_card {F : Poly k n} (hom : F.IsHomogeneous 3)
    (hn : 0<n) (dim : affineDim (singularCone F)=r) (pos : 0<r) :
    {C | maxSingularComponent F C}.Finite ∧ {C | maxSingularComponent F C}.ncard≤3*2^n := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let derivatives := List.ofFn (fun i ↦ pderiv i F)
  let I := Ideal.span {F}
  let J := I ⊔ Ideal.span {g | g∈derivatives}
  have first : projectiveDegreeCover I 3 := by simpa [I] using (ambientProjective_degreeCover k N).formSection hom (by decide)
  have quad (g) (hg : g∈derivatives) : g.IsHomogeneous 2 := by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg;exact hom.pderiv
  have covered : projectiveDegreeCover J (3*2^(N+1)) := by
    simpa only [J,derivatives,List.length_ofFn,Nat.mul_comm 3] using first.formSections derivatives quad (by decide)
  apply covered.maxSingularComponents _ dim pos
  ext x
  change x∈zeroLocus k (Ideal.span {F} ⊔ Ideal.span {g | g∈derivatives}) ↔ _
  rw [←Ideal.span_union,zeroLocus_span]
  simp only [Set.forall_mem_union,Set.forall_mem_singleton,Set.mem_ofPred_eq,derivatives,
    List.forall_mem_ofFn_iff,MvPolynomial.aeval_eq_eval]
  rfl

end DimensionGrowth
