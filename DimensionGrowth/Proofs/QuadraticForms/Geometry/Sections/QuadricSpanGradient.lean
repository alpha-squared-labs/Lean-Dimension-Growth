/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpans
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The gradient line on the span of a maximal quadric component.
All equations are in the original coordinates. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] {n : ℕ}

/-- A cubic and its first derivatives cannot all be multiples of the
same irreducible quadric unless the cubic vanishes identically. -/
theorem cubic_zero_of_quadric_divides_derivatives {q f : Poly k n}
    (hom : q.IsHomogeneous 2) (irr : Irreducible q) (degree : f.totalDegree ≤ 3)
    (factor : q ∣ f) (deriv : ∀ i, q ∣ pderiv i f) : f = 0 := by
  obtain ⟨l,eq⟩ := factor
  by_contra nz
  have lnz : l ≠ 0 := fun zero ↦ nz (by rw [eq,zero,mul_zero])
  have qdeg := hom.totalDegree irr.ne_zero
  obtain ⟨j,dnz⟩ : ∃ j, pderiv j q ≠ 0 := by
    by_contra! zero
    have euler := hom.sum_X_mul_pderiv
    simp only [zero,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at euler
    have two : (2:Poly k n) ≠ 0 := by
      simpa only [map_ofNat] using (map_ne_zero C).mpr (NeZero.ne (2:k))
    exact irr.ne_zero ((mul_eq_zero.mp euler.symm).resolve_left (by simpa only [Nat.cast_ofNat] using two))
  have dif := dvd_sub (deriv j) (dvd_mul_right q (pderiv j l))
  rw [eq,pderiv_mul,add_sub_cancel_right] at dif
  rcases irr.prime.dvd_or_dvd dif with dv | dv
  · have small := (totalDegree_le_of_dvd_of_isDomain dv dnz).trans
      (show (pderiv j q).IsHomogeneous 1 from hom.pderiv).totalDegree_le
    omega
  · have lower := totalDegree_le_of_dvd_of_isDomain dv lnz
    rw [eq,totalDegree_mul_of_isDomain irr.ne_zero lnz] at degree
    omega

/-- A codimension-one singular component in its own span has a unique
ambient normal direction there. One actual coordinate derivative cuts
out the component on its span. Every other derivative is its constant
multiple on that span. The span itself lies in the cubic and in the
normal hyperplane. -/
theorem singularSpan_gradientLine [Infinite k] [NeZero (3:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (S : Set (Vec k n)) (component : maxSingularComponent F S) {d : ℕ}
    (dim : affineDim (singularCone F) = d)
    (codim : d+1 = finrank k (Submodule.span k S)) :
    let U := Submodule.span k S
    ∃ (i : Fin n) (y : Vec k n), y i = 1 ∧ (∃ x ∈ U, eval x (pderiv i F) ≠ 0) ∧
      (∀ x ∈ U, ∀ j, eval x (pderiv j F) = eval x (pderiv i F)*y j) ∧
      (∀ x ∈ U, eval x F = 0 ∧ dot y x = 0) ∧
      S = {x | x ∈ U ∧ eval x (pderiv i F) = 0} := by
  intro U
  change d+1 = finrank k U at codim
  obtain ⟨L,J,inv,rangeL,image,span,dimension⟩ := spanCoordinates S
  change LinearMap.range L = U at rangeL
  let T := L ⁻¹' S
  have dimT : affineDim T = d := dimension.trans (component.2.2.2.trans dim)
  have origin : 0 ∈ S := by
    by_contra h
    have empty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      h (by simpa using component.1.2 0 x hx)
    exact component.2.1.ne_top (empty ▸ vanishingIdeal_empty)
  obtain ⟨w,outside⟩ : ∃ w, L w ∉ singularCone F := by
    by_contra! enclosed
    have h := linearImage_dimension_le (singularCone F) Set.univ L J (fun x _ ↦ enclosed x)
      (fun x _ ↦ inv x)
    rw [affineDim_univ,dim] at h
    have : finrank k U ≤ d := by exact_mod_cast h
    omega
  obtain ⟨i,test⟩ : ∃ i, eval (L w) (pderiv i F) ≠ 0 := by
    by_contra! zero
    have euler := congrArg (eval (L w)) hom.sum_X_mul_pderiv
    simp only [map_sum,map_mul,zero,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at euler
    exact outside ⟨(mul_eq_zero.mp euler.symm).resolve_left
      (by simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using NeZero.ne (3:k)),zero⟩
  let q := linearPullback L (pderiv i F)
  have qh : q.IsHomogeneous 2 := homogeneous_linearPullback L hom.pderiv
  have qw : eval w q ≠ 0 := fun zero ↦ test ((eval_linearPullback L w (pderiv i F)).symm.trans zero)
  have qnz : q ≠ 0 := fun z ↦ qw (by rw [z,map_zero])
  have onT (j) : linearPullback L (pderiv j F) ∈ vanishingIdeal k T :=
    fun x hx ↦ (eval_linearPullback ..).trans ((component.2.2.1 hx).2 j)
  have h0 : 0 ∈ T := by simpa [T] using origin
  have primeT := prime_linear_preimage component.2.1 inv image
  obtain ⟨irr,divide⟩ := spanningCone_quadricDivisibility T h0 primeT span dimT codim q qh qnz (onT i)
  have scalar (j : Fin n) : ∃ a : k, linearPullback L (pderiv j F) = q*C a := by
    obtain ⟨l,eq⟩ := divide _ (onT j)
    by_cases z : l=0
    · exact ⟨0,by simpa only [z,C_0] using eq⟩
    have deg := (homogeneous_linearPullback L (show (pderiv j F).IsHomogeneous 2 from hom.pderiv)).totalDegree_le
    rw [eq,totalDegree_mul_of_isDomain qnz z,qh.totalDegree qnz] at deg
    exact ⟨_,eq.trans (congrArg (q*·) (totalDegree_eq_zero_iff_eq_C.mp (by omega)))⟩
  choose y hy using scalar
  have gradient (x : Vec k _) (j : Fin n) : eval (L x) (pderiv j F) = eval (L x) (pderiv i F)*y j := by
    rw [← eval_linearPullback,hy,map_mul,eval_C]
    exact congrArg (· * y j) (eval_linearPullback ..)
  have identity : y i = 1 := by
    apply mul_left_cancel₀ test
    simpa using (gradient w i).symm
  have restrictedSing (x : Vec k _) (hx : x ∈ T) : x ∈ singularCone (linearPullback L F) := by
    obtain ⟨zero,van⟩ := component.2.2.1 hx
    apply (singular_linearPullback_iff L F x).mpr
    exact ⟨zero,fun v _ ↦ by simp [gradientAt,dot,van]⟩
  have zero := cubic_zero_of_quadric_divides_derivatives qh irr (homogeneous_linearPullback L hom).totalDegree_le
    (divide _ (fun x hx ↦ (restrictedSing x hx).1)) (fun j ↦ divide _ (fun x hx ↦ (restrictedSing x hx).2 j))
  have all : w ∈ singularCone (linearPullback L F) := by rw [zero]; simp [singularCone]
  have tangent := ((singular_linearPullback_iff L F w).mp all).2
  refine ⟨i,y,identity,⟨L w,rangeL ▸ LinearMap.mem_range_self L w,test⟩,?_,?_,?_⟩
  · rintro x hx j
    obtain ⟨z,rfl⟩ := rangeL.symm ▸ hx
    exact gradient z j
  · intro x hx
    obtain ⟨z,rfl⟩ := rangeL.symm ▸ hx
    refine ⟨(eval_linearPullback ..).symm.trans (zero ▸ map_zero _),?_⟩
    have h := tangent (L z) (LinearMap.mem_range_self L z)
    have prod : eval (L w) (pderiv i F)*dot y (L z) = 0 := by
      have gv : gradientAt F (L w) = eval (L w) (pderiv i F) • y := funext (gradient w)
      change (L z) ⬝ᵥ gradientAt F (L w) = 0 at h
      rw [gv,dotProduct_smul,smul_eq_mul,dotProduct_comm (L z) y] at h
      exact h
    exact (mul_eq_zero.mp prod).resolve_left test
  · ext x
    constructor
    · exact fun hx ↦ ⟨Submodule.subset_span hx,(component.2.2.1 hx).2 i⟩
    · rintro ⟨hu,van⟩
      obtain ⟨z,rfl⟩ := rangeL.symm ▸ hu
      apply component.1.1.subset
      intro P hP
      have mem : linearPullback L P ∈ vanishingIdeal k T := fun x hx ↦ (eval_linearPullback ..).trans (hP _ hx)
      obtain ⟨g,eq⟩ := divide _ mem
      change eval (L z) P = 0
      rw [← eval_linearPullback,eq,map_mul,show eval z q = 0 from (eval_linearPullback ..).trans van,zero_mul]

end DimensionGrowth
