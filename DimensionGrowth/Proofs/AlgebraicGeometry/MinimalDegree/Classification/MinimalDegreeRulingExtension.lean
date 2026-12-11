/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeRulingDensity
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollLengthenedBlock
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Recovery of the source scroll when the exceptional plane of its
inner projection is a member of the projected ruling at infinity. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ScrollBlocks.RulingProjection

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n r : ℕ}
    {a : Fin r → ℕ} {L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)}
    {S : Set (Vec k (n+1))} (D : RulingProjection S a L)

/-- The original embedded source is a scroll if its projected tangent
space is the ruling at infinity and the projected block degrees sum to
at least two. -/
theorem scroll_of_infinity (cl : algebraicSet S) (pr : (vanishingIdeal k S).IsPrime)
    (dim : affineDim S=↑(r+1)) (nz : D.p≠0)
    (inside : D.T '' S⊆zeroLocus k (vanishingIdeal k (scrollParameters a L))) (degree : 2≤∑ i,a i) :
    scroll S := by
  classical
  obtain ⟨h,pos⟩ : ∃ h,0<a h := by
    by_contra! none
    simp only [Nat.le_zero] at none
    simp [none] at degree
  have large : (∃ i,i≠h ∧ 0<a i) ∨ 2≤a h := by
    by_cases has : ∃ i,i≠h ∧ 0<a i
    · exact Or.inl has
    have eq : (∑ i,a i)=a h := Finset.sum_eq_single h (fun i _ ne ↦ Nat.eq_zero_of_not_pos (fun p ↦ has ⟨i,ne,p⟩))
      (by simp)
    exact Or.inr (eq ▸ degree)
  obtain ⟨b,bd,graph⟩ := D.polynomialGraph h pos large
  let G (t : k) (u : Vec k r) := D.R (rulingMap a L (some t) u)+(∑ i,u i*(b i).eval t) • D.p
  let V : Set (Vec k (n+1)) := {x | ∃ t u,x=G t u}
  have dense : vanishingIdeal k V=vanishingIdeal k S := D.polynomialGraph_dense cl pr inside h pos b graph
  have tp : D.T D.p=0 := LinearMap.mem_ker.mp (D.ker ▸ Submodule.mem_span_singleton_self D.p)
  have sectionG (t u) : D.T (G t u)=rulingMap a L (some t) u := by simp [G,D.split,tp]
  obtain ⟨f,unit⟩ := Module.Projective.exists_dual_eq_one k nz
  let row (i : Fin r) (j : Fin (a i+1)) : Module.Dual k (Vec k (n+1)) :=
    ((LinearMap.proj j).comp (LinearMap.proj i)).comp (L.toLinearMap.comp D.T)
  let low := ∑ i,∑ j : Fin (a i+1),(b i).coeff j.val • row i j
  let z := f-(f.comp D.R).comp D.T-low
  have zp : z D.p=1 := by simp [z,low,row,tp,unit]
  let w (i : Fin r) := (b i).coeff (a i+1)
  have expansion (t : k) (i : Fin r) : (b i).eval t=
      (∑ j : Fin (a i+1),(b i).coeff j.val*t^j.val)+w i*t^(a i+1) := by
    rw [Polynomial.eval_eq_sum_range' (n:=a i+1+1) (by have := bd i;omega),Finset.sum_range_succ]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (b i).coeff m*t^m)]
  have top (t u) : z (G t u)=∑ i,w i*u i*t^(a i+1) := by
    have raw : f (G t u)=f (D.R (rulingMap a L (some t) u))+∑ i,u i*(b i).eval t := by simp [G,unit]
    change f (G t u)-f (D.R (D.T (G t u)))-low (G t u)=_
    rw [raw,sectionG,add_sub_cancel_left]
    simp only [low,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,row,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,LinearMap.proj_apply,sectionG,rulingMap_finite,expansion,mul_add,
      Finset.sum_add_distrib,Finset.mul_sum]
    rw [add_sub_right_comm]
    have cancel : (∑ i,∑ j : Fin (a i+1),u i*((b i).coeff j.val*t^j.val))=
        ∑ i,∑ j : Fin (a i+1),(b i).coeff j.val*(u i*t^j.val) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _ ↦ by ring)
    rw [cancel,sub_self,zero_add]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  let P := Finset.univ.filter (fun i ↦ w i≠0)
  have nonempty : P.Nonempty := by
    by_contra empty
    have zero (i) : w i=0 := by
      by_contra ne
      exact empty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
    have van : functionalPolynomial z∈vanishingIdeal k V := by
      rintro _ ⟨t,u,rfl⟩
      change eval (G t u) (functionalPolynomial z)=0
      simp [eval_functionalPolynomial,top,zero]
    rw [dense] at van
    have kill : eval D.p (functionalPolynomial z)=0 := van D.p D.on
    simp [eval_functionalPolynomial,zp] at kill
  obtain ⟨g,member,least⟩ := P.exists_min_image a nonempty
  have nonzero := (Finset.mem_filter.mp member).2
  obtain ⟨E,frame⟩ := lengthenedFrame a L D.T D.p D.ker ((w g)⁻¹ • z)
    (by simp [zp,nonzero]) g (fun i ↦ (w g)⁻¹*w i) (inv_mul_cancel₀ nonzero)
    (fun i hw ↦ least i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,right_ne_zero_of_mul hw⟩))
  apply scroll_of_minors (lengthen a g) E cl dim
  intro x hx i j
  have van : minor (lengthen a g) E i j∈vanishingIdeal k V := by
    rintro _ ⟨t,u,rfl⟩
    obtain ⟨v,hv⟩ := frame (G t u) t u (sectionG t u) (by
      simp only [LinearMap.smul_apply,smul_eq_mul,top,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by ring))
    apply minorIdeal_le (lengthen a g) E (minor_mem _ _ _ _) (G t u)
    exact ⟨1,t,v,fun i j ↦ by simpa using hv i j⟩
  rw [dense] at van
  exact van x hx

end DimensionGrowth.ScrollBlocks.RulingProjection
