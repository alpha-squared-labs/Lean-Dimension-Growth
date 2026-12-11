/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollMatrix
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Nullstellensatz

/-! From the two local scroll equations to the determinant of the
original cubic. The cover is required to reach all points of the
projected quadric. Rank-four and rank-three block parametrizations
include the zero block and all free coordinates. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n p : ℕ}

/-- A chart parametrization is recorded by its polynomial coordinates. -/
@[expose] def scrollParameterValue (P : Fin n → Poly k p) (y : Vec k p) : Vec k n :=
  fun i ↦ eval y (P i)

theorem scrollParameter_eval (P : Fin n → Poly k p) (F : Poly k n) (y : Vec k p) :
    eval y (aeval P F)=eval (scrollParameterValue P y) F := by
  change aeval (R:=k) y (aeval P F)=_
  rw [comp_aeval_apply,aeval_eq_eval]
  rfl

namespace ScrollMatrixBlock

/-- The wedge of a parametrizing binary vector with one scroll's
third column. All linear forms are taken on the original vector. -/
def scrollEquation (P : Fin n → Poly k p) (u v : Poly k p) (e f : Dual k (Vec k n)) : Poly k p :=
  u*aeval P (functionalPolynomial f)-v*aeval P (functionalPolynomial e)

private theorem scrollEquation_eval (P : Fin n → Poly k p) (u v : Poly k p)
    (e f : Dual k (Vec k n)) (y : Vec k p) :
    eval y (scrollEquation P u v e f)=eval y u*f (scrollParameterValue P y)-eval y v*e (scrollParameterValue P y) := by
  simp only [scrollEquation,map_sub,map_mul,scrollParameter_eval,eval_functionalPolynomial]

/-- The pullback of the cubic cuts out the two indicated scroll
divisors on the two specified principal charts. -/
@[expose] def chartIdentities (T : ScrollMatrixBlock k n) (F : Poly k n)
    (P : Fin n → Poly k p) (u v w z D E : Poly k p) : Prop :=
  ∀ mask∈({D,E} : Set (Poly k p)), chartPrincipalIdeal mask (aeval P F)=chartPrincipalIdeal mask
    (scrollEquation P u v T.e T.f * scrollEquation P w z T.g T.h)

/-- Two local principal ideal identities for the reduced scroll
divisors suffice for the original three-by-three determinant. -/
theorem determinantWithMinor_of_scrollCharts [IsAlgClosed k] (T : ScrollMatrixBlock k n) {F : Poly k n}
    (hom : F.IsHomogeneous 3) (irr : Irreducible T.quadric) (P : Fin n → Poly k p) (u v w z D E : Poly k p)
    (cover : ∀ x, eval x T.quadric=0 → ∃ y, scrollParameterValue P y=x)
    (block : ∀ y, let x := scrollParameterValue P y
      T.a x=eval y u*eval y w ∧ T.b x=eval y u*eval y z ∧
      T.c x=eval y v*eval y w ∧ T.d x=eval y v*eval y z)
    (masks : IsRelPrime D E)
    (charts : T.chartIdentities F P u v w z D E) :
    determinantWithMinor T.quadric F := by
  obtain ⟨s,_,eq⟩ := scrollDivisors_scalar_of_chartIdeals _ _ D E masks
    (charts D (Set.mem_insert ..)) (charts E (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  apply T.determinantWithMinor_of_quadricPair hom irr s
  intro x zero
  obtain ⟨y,rfl⟩ := cover x zero
  obtain ⟨ha,hb,hc,hd⟩ := block y
  have val := congrArg (eval y) eq
  rw [scrollParameter_eval,map_mul,eval_C,map_mul,scrollEquation_eval,scrollEquation_eval] at val
  rw [T.adjugatePair_on_parameter _ _ _ _ _ ha hb hc hd]
  exact val

theorem determinant_of_scrollCharts [IsAlgClosed k] (T : ScrollMatrixBlock k n) {F : Poly k n}
    (hom : F.IsHomogeneous 3) (irr : Irreducible T.quadric) (P : Fin n → Poly k p) (u v w z D E : Poly k p)
    (cover : ∀ x, eval x T.quadric=0 → ∃ y, scrollParameterValue P y=x)
    (block : ∀ y, let x := scrollParameterValue P y
      T.a x=eval y u*eval y w ∧ T.b x=eval y u*eval y z ∧
      T.c x=eval y v*eval y w ∧ T.d x=eval y v*eval y z)
    (masks : IsRelPrime D E) (charts : T.chartIdentities F P u v w z D E) :
    ∃ L : Vec k n →ₗ[k] Mat k 3, ∀ x, eval x F=(L x).det :=
  (T.determinantWithMinor_of_scrollCharts hom irr P u v w z D E cover block masks charts).forget

/-- At a rank-four block the two third columns cannot both give
equations in the same ruling. Rescaling the rank-one decomposition
makes the alleged product four times larger while fixing the cubic.
Transposing the block gives the identical assertion for the other ruling. -/
theorem sameRuling_impossible_of_not_dvd [IsAlgClosed k] [CharZero k] (T : ScrollMatrixBlock k n) {F : Poly k n}
    (proper : ¬T.quadric ∣ F) (irr : Irreducible T.quadric) (s : k)
    (same : ∀ (x : Vec k n) (u v w z : k), T.a x=u*w → T.b x=u*z → T.c x=v*w → T.d x=v*z →
      eval x F=s*((u*T.f x-v*T.e x)*(u*T.h x-v*T.g x))) : False := by
  let I := Ideal.span ({T.quadric} : Set (Poly k n))
  have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have van : F∈vanishingIdeal k (zeroLocus k I) := by
    intro x hx
    have zero : eval x T.quadric=0 := hx _ (Ideal.mem_span_singleton_self _)
    simp only [quadric,map_sub,map_mul,eval_functionalPolynomial] at zero
    obtain ⟨u,v,w,z,ha,hb,hc,hd⟩ := segreBlock_parameters _ _ _ _ zero
    have equation := same x u v w z ha hb hc hd
    have scaled := same x (2*u) (2*v) (w/2) (z/2) (by rw [ha];ring) (by rw [hb];ring)
      (by rw [hc];ring) (by rw [hd];ring)
    change eval x F=0
    linear_combination (4*equation-scaled)/3
  rw [vanishingIdeal_zeroLocus_eq_radical,prime.radical] at van
  exact proper (Ideal.mem_span_singleton.mp van)

theorem sameRuling_impossible [IsAlgClosed k] [CharZero k] (T : ScrollMatrixBlock k n) {F : Poly k n}
    (hom : F.IsHomogeneous 3) (irreducible : Irreducible F) (irr : Irreducible T.quadric) (s : k)
    (same : ∀ (x : Vec k n) (u v w z : k), T.a x=u*w → T.b x=u*z → T.c x=v*w → T.d x=v*z →
      eval x F=s*((u*T.f x-v*T.e x)*(u*T.h x-v*T.g x))) : False := by
  apply T.sameRuling_impossible_of_not_dvd _ irr s same
  intro dvd
  have backwards := (irr.associated_of_dvd irreducible dvd).symm.dvd
  have degree := totalDegree_le_of_dvd_of_isDomain backwards irr.ne_zero
  rw [hom.totalDegree irreducible.ne_zero,T.homogeneous_quadric.totalDegree irr.ne_zero] at degree
  omega

end ScrollMatrixBlock
end DimensionGrowth
