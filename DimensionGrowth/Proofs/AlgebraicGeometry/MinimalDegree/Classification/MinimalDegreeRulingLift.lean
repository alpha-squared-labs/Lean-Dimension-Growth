/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeLinearLift
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRulingPlanes
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Division

/-! If the exceptional tangent plane is a ruling at infinity, the inverse
quadratic fractions extend linearly across every finite ruling, even
when the scroll is a cone with only one positive block. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {r n : ℕ}
    {a : Fin r → ℕ} {L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)}
    {S : Set (Vec k (n+1))}

/-- The quadratic data of inner projection with exceptional plane the
ruling at infinity in the specified block coordinates. -/
structure RulingProjection (S : Set (Vec k (n+1))) (a : Fin r → ℕ)
    (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)) where
  p : Vec k (n+1)
  on : p∈S
  T : Vec k (n+1) →ₗ[k] Vec k n
  R : Vec k n →ₗ[k] Vec k (n+1)
  split : ∀ y,T (R y)=y
  ker : T.ker=k ∙ p
  normals : (innerProjectionNormal S p R).range=(rulingPlane a L none).dualAnnihilator
  image : scrollParameters a L ⊆ zeroLocus k (vanishingIdeal k (T '' S))
  quadrics : ∀ x,(∀ q : coneQuadrics S,eval x q.val=0) → x∈S

namespace RulingProjection
variable (D : RulingProjection S a L)

omit [IsAlgClosed k] [CharZero k] in
theorem coordinateNormal (i : Fin r) (j : Fin (a i)) :
    ∃ q : coneQuadrics S,∀ y,innerProjectionNormal S D.p D.R q y=L y i j.castSucc := by
  let H : Module.Dual k (Vec k n) := ((LinearMap.proj j.castSucc).comp (LinearMap.proj i)).comp L.toLinearMap
  have member : H∈(rulingPlane a L none).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    rw [←rulingMap_range] at hx
    obtain ⟨u,rfl⟩ := hx
    change L (rulingMap a L none u) i j.castSucc=0
    simp only [rulingMap_infinity,Fin.val_castSucc,ite_eq_right (ne_of_lt j.isLt)]
  rw [←D.normals] at member
  obtain ⟨q,eq⟩ := member
  exact ⟨q,fun y ↦ DFunLike.congr_fun eq y⟩

private def numerator (t : k) (q : coneQuadrics S) :=
  -linearPullback (rulingMap a L (some t)) (linearPullback D.R q.val)

omit [IsAlgClosed k] [CharZero k] in
private theorem eval_numerator (t : k) (q : coneQuadrics S) (u : Vec k r) :
    eval u (D.numerator t q)= -eval (D.R (rulingMap a L (some t) u)) q.val := by
  simp [numerator,eval_linearPullback]

omit [IsAlgClosed k] in
private theorem cross (t : k) (q s : coneQuadrics S) (u : Vec k r) :
    eval u (D.numerator t q)*innerProjectionNormal S D.p D.R s (rulingMap a L (some t) u)=
    eval u (D.numerator t s)*innerProjectionNormal S D.p D.R q (rulingMap a L (some t) u) := by
  rw [D.eval_numerator,D.eval_numerator,neg_mul,neg_mul]
  apply congrArg Neg.neg
  simpa only [eval_linearPullback] using innerProjectionNormal_cross D.p D.on D.T D.R D.split D.ker q s
    (D.image (rulingPlane_subset_parameters a L (some t) (rulingMap_range a L (some t) ▸
      LinearMap.mem_range_self (rulingMap a L (some t)) u)))

private theorem coordinate_dvd (t : k) (h : Fin r)
    (large : (∃ i,i≠h ∧ 0<a i) ∨ 2≤a h)
    (q : coneQuadrics S) (coord : ∀ y,innerProjectionNormal S D.p D.R q y=L y h 0) :
    X h ∣ D.numerator t q := by
  classical
  have first (b : k) (u : Vec k r) :
      innerProjectionNormal S D.p D.R q (rulingMap a L (some b) u)=u h := by
    simp [coord,rulingMap_finite]
  by_cases others : ∃ i,i≠h ∧ 0<a i
  · obtain ⟨i,ne,hi⟩ := others
    obtain ⟨s,hs⟩ := D.coordinateNormal i ⟨0,hi⟩
    have rel : D.numerator t q*X i=D.numerator t s*X h := by
      apply MvPolynomial.funext
      intro u
      simpa [hs,first,rulingMap_finite] using D.cross t q s u
    exact ((prime_X (R:=k) (i:=h)).dvd_or_dvd (rel ▸ dvd_mul_left (X h) _)).resolve_right (fun e ↦ ne (X_dvd_X.mp e).symm)
  have two := large.resolve_left others
  obtain ⟨s,hs⟩ := D.coordinateNormal h ⟨1,by omega⟩
  have relation (b : k) : D.numerator b s=C b*D.numerator b q := by
    apply mul_right_cancel₀ (X_ne_zero (R:=k) h)
    apply MvPolynomial.funext
    intro u
    have e := D.cross b q s u
    simp only [hs,rulingMap_finite,Fin.val_castSucc,first,pow_one] at e
    simp only [map_mul,eval_C,eval_X]
    linear_combination -e
  let J : Ideal (Poly k r) := Ideal.span {X h}
  have prime : J.IsPrime := (Ideal.span_singleton_prime (X_ne_zero h)).mpr prime_X
  have van : D.numerator t q∈vanishingIdeal k (zeroLocus k J) := by
    intro u hu
    have zero : u h=0 := (eval_X h).symm.trans (hu (X h) (Ideal.subset_span (by simp)))
    have same (b : k) : rulingMap a L (some b) u=rulingMap a L (some t) u := by
      apply L.injective
      ext i j
      rw [rulingMap_finite,rulingMap_finite]
      by_cases eq : i=h
      · simp [eq,zero]
      have small : a i=0 := Nat.eq_zero_of_not_pos (fun positive ↦ others ⟨i,eq,positive⟩)
      have jz : j.val=0 := by have := j.isLt; omega
      simp [jz]
    have ev (b : k) (v : coneQuadrics S) : eval u (D.numerator b v)=eval u (D.numerator t v) := by
      rw [D.eval_numerator,D.eval_numerator,same]
    have e0 := congrArg (eval u) (relation 0)
    have e1 := congrArg (eval u) (relation 1)
    simp only [map_mul,eval_C,zero_mul,one_mul,ev] at e0 e1
    exact e1.symm.trans e0
  rw [vanishingIdeal_zeroLocus_eq_radical,prime.radical] at van
  exact Ideal.mem_span_singleton.mp van

/-- On every finite ruling the missing coordinate is a linear function
of all the block weights, including those belonging to the vertex. -/
theorem finiteGraph (t : k) (h : Fin r) (pos : 0<a h) (large : (∃ i,i≠h ∧ 0<a i) ∨ 2≤a h) :
    ∃ l : Module.Dual k (Vec k r),∀ u,D.R (rulingMap a L (some t) u)+l u • D.p∈S := by
  classical
  obtain ⟨q,coord⟩ := D.coordinateNormal h ⟨0,pos⟩
  have coord0 (y) : innerProjectionNormal S D.p D.R q y=L y h 0 := coord y
  obtain ⟨Q,eq⟩ := D.coordinate_dvd t h large q coord0
  have hom : (D.numerator t q).IsHomogeneous 2 :=
    (homogeneous_linearPullback _ (homogeneous_linearPullback _ q.property.1)).neg
  have fac : D.numerator t q=X h*homogeneousComponent 1 Q := by
    have e := congrArg (homogeneousComponent 2) (eq.trans (mul_comm _ Q))
    rw [homogeneousComponent_eq_self hom,component_mul_form (isHomogeneous_X (R:=k) h)] at e
    simpa only [ite_eq_left (by decide : 1≤2),Nat.reduceSub,mul_comm (X h)] using e
  obtain ⟨w,hw⟩ := homogeneous_one (homogeneousComponent_mem 1 Q)
  let l := dotProductEquiv k (Fin r) w
  have ev (u : Vec k r) : eval u (homogeneousComponent 1 Q)=l u := by
    simp [hw,l,linForm,dotProductEquiv,dotProduct]
  refine ⟨l,fun u ↦ D.quadrics _ (fun s ↦ ?_)⟩
  let A := (innerProjectionNormal S D.p D.R s).comp (rulingMap a L (some t))
  have all : D.numerator t s=homogeneousComponent 1 Q*functionalPolynomial A := by
    apply mul_right_cancel₀ (X_ne_zero (R:=k) h)
    calc
      D.numerator t s*X h=D.numerator t q*functionalPolynomial A := by
        apply MvPolynomial.funext
        intro v
        simpa [A,eval_functionalPolynomial,coord0,rulingMap_finite] using D.cross t s q v
      _ = _ := by rw [fac];ring
  have e := congrArg (eval u) all
  rw [D.eval_numerator,map_mul,ev,eval_functionalPolynomial] at e
  rw [innerProjectionNormal_graph D.p D.on,eval_linearPullback]
  change eval (D.R (rulingMap a L (some t) u)) s.val+l u*A u=0
  linear_combination -e

end RulingProjection
end DimensionGrowth.ScrollBlocks
