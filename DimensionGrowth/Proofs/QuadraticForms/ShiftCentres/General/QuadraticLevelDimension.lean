/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreFiniteBase
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! In a homogeneous system of quadrics the affine zero level bounds the
dimension of every other level. In the inverse image of the line through
the output, compare two slices of the same conical component. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {t f : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every affine level of the quadratic outputs has dimension at most that
of the zero level, even when the map has exceptional fibres. -/
theorem quadraticLevel_dimension_le_zero (Q : Fin f → Poly k t) (quad : ∀ i, (Q i).IsHomogeneous 2)
    (y : Vec k f) :
    affineDim {x | (fun i ↦ eval x (Q i)) = y} ≤
      affineDim {x | (fun i ↦ eval x (Q i)) = (0 : Vec k f)} := by
  classical
  by_cases zero : y = 0
  · rw [zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp zero
  change y i ≠ 0 at hi
  let A := Q i
  let G (j : Fin f) := C (y i) * Q j - C (y j) * A
  let J := Ideal.span (Set.range G)
  have homogeneous : J.IsHomogeneous (homogeneousSubmodule (Fin t) k) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨j,rfl⟩
    exact ⟨2, ((quad j).C_mul _).sub ((quad i).C_mul _)⟩
  let I := vanishingIdeal k ({x | (fun i ↦ eval x (Q i)) = y})
  have inI : J ≤ I := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩ x hx
    have val (h : Fin f) : eval x (Q h) = y h := congrFun (show (fun i ↦ eval x (Q i)) = y from hx) h
    change eval x (G j) = 0
    simp [G,A,val,mul_comm]
  have slice : A - C (y i) ∈ I := by
    intro x hx
    change eval x (A - C (y i)) = 0
    simpa only [map_sub,eval_C,sub_eq_zero] using
      (show eval x A = y i from congrFun (show (fun i ↦ eval x (Q i)) = y from hx) i)
  let O := vanishingIdeal k ({0} : Set (Vec k t))
  have atZero : eval 0 A = 0 := by
    rw [eval_zero]
    exact (quad i).coeff_eq_zero (d := 0) (by simp)
  apply quotientDimension_of_components I
  intro P₁ hP₁
  have := hP₁.isPrime
  obtain ⟨P,hP,pq⟩ := Ideal.exists_minimalPrimes_le (J := P₁) (inI.trans hP₁.le)
  have := hP.isPrime
  have homP := homogeneous_minimal_prime homogeneous hP
  have through : P ≤ O := by
    intro g hg
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    change eval 0 g = 0
    rw [eval_zero]
    by_contra nz
    have mem := homogeneousComponent_mem_of_mem homP hg 0
    rw [homogeneousComponent_zero] at mem
    exact hP.isPrime.ne_top (P.eq_top_of_isUnit_mem mem ((isUnit_iff_ne_zero.mpr nz).map C))
  have proper : A - C (y i) ∉ P := by
    intro h
    have v := (mem_vanishingIdeal_singleton_iff _ _).mp (through h)
    change eval 0 (A - C (y i)) = 0 at v
    rw [map_sub,eval_C,atZero,zero_sub,neg_eq_zero] at v
    exact hi v
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor pq)
    (Ideal.Quotient.factor_surjective pq)
    (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk P (A-C (y i)) ≠ 0 from
      fun z ↦ proper (Ideal.Quotient.eq_zero_iff_mem.mp z)))
    (show Ideal.Quotient.factor pq (Ideal.Quotient.mk P (A-C (y i))) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (hP₁.le slice))
  obtain ⟨R,prime,pr,cuts,lower⟩ := successiveCuts_dimension O [A]
    (by simpa only [List.mem_singleton,forall_eq] using
      (show A ∈ O from (mem_vanishingIdeal_singleton_iff _ _).mpr atZero)) P hP.isPrime through
  have sub : zeroLocus k R ⊆ {x | (fun i ↦ eval x (Q i)) = (0 : Vec k f)} := by
    intro x hx
    have hA : eval x A = 0 := hx _ (cuts _ List.mem_cons_self)
    apply funext
    intro j
    have van : eval x (G j) = 0 := hx _ (pr (hP.le (Ideal.subset_span ⟨j,rfl⟩)))
    simpa [G,hA,hi] using van
  have dim := affineDim_mono sub
  change ringKrullDim (_ ⧸ vanishingIdeal k (zeroLocus k R)) ≤ _ at dim
  rw [IsPrime.vanishingIdeal_zeroLocus] at dim
  simp only [List.length_singleton,Nat.cast_one] at lower
  exact (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp
    (drop.trans (lower.trans (add_le_add_left dim 1)))

/-- The same level bound for the independent outputs of a normal model. -/
theorem normalForms_fiber_dimension_le_zero (M : NormalForms k t f) (y : Vec k f) :
    affineDim (M.fiber y) ≤ affineDim (M.fiber 0) :=
  quadraticLevel_dimension_le_zero M.outputs M.quadratic y

/-- For a finite projective base, the hypothesis on every affine level in
the endpoint geometry follows, including the level of the origin. -/
theorem normalForms_finiteBase_fibers (M : NormalForms k t f) (finite : M.base.Finite) (y : Vec k f) :
    dimAtMost (M.fiber y) 1 :=
  dimAtMost_of_affineDim_le _ ((normalForms_fiber_dimension_le_zero M y).trans
    (affineDim_le_of_dimAtMost (normalForms_finiteBase_zeroFiber_dimAtMost M finite)))

end DimensionGrowth
