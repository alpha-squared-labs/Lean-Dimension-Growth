/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PairTest
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SmoothConicFrames
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowComparison
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d r : ℕ}

structure PlaneCurve (k : Type) [Field k] where
  y : Vec k 4
  Q : Poly k 4
  nz : y ≠ 0
  hom : Q.IsHomogeneous 2
  reg : ∀ z : Vec k 4, dot y z = 0 → eval z Q = 0 → z ≠ 0 →
      LinearIndependent k ![y,gradientAt Q z]

namespace PlaneCurve

variable (C : PlaneCurve k)

def pts := {z : Vec k 4 | dot C.y z = 0 ∧ eval z C.Q = 0}

theorem coord :
    ∃ L : Vec k 3 →ₗ[k] Vec k 4, Function.Injective L ∧ L.range = flat C.y ∧
      Irreducible (linearPullback L C.Q) :=
  smoothPlaneConic_exists_frame C.y C.nz C.Q C.hom C.reg

theorem smul (t : k) {z : Vec k 4} (h : z ∈ C.pts) : t • z ∈ C.pts := by
  change C.y ⬝ᵥ z = 0 ∧ _ at h
  change C.y ⬝ᵥ (t • z) = 0 ∧ _
  rw [dotProduct_smul,h.1,smul_zero,C.hom.eval_smul,h.2,mul_zero]
  exact ⟨rfl,rfl⟩

theorem closed : zeroLocus k (vanishingIdeal k C.pts) = C.pts := by
  refine Set.Subset.antisymm ?_ ?_
  swap
  · intro z hz f hf;exact hf z hz
  intro z hz
  have y : linForm C.y ∈ vanishingIdeal k C.pts := fun w hw ↦ (evLin ..).trans hw.1
  exact ⟨(evLin ..).symm.trans (hz _ y),hz _ (show C.Q ∈ vanishingIdeal k C.pts from fun _ h ↦ h.2)⟩

theorem param {L : Vec k 3 →ₗ[k] Vec k 4} (ran : L.range = flat C.y) :
    C.pts = L '' zeroLocus k (Ideal.span {linearPullback L C.Q}) := by
  ext z
  constructor
  · intro hz
    obtain ⟨v,rfl⟩ : z ∈ L.range := by rw [ran];exact hz.1
    exact ⟨v,by rw [zeroLocus_span];intro f hf;obtain rfl := Set.mem_singleton_iff.mp hf
                rw [aeval_eq_eval,eval_linearPullback];exact hz.2,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨ran.le (show L v ∈ L.range from ⟨v,rfl⟩),
    (eval_linearPullback ..).symm.trans (hv _ (Ideal.subset_span (by simp)))⟩

theorem idealTest {L : Vec k 3 →ₗ[k] Vec k 4} (ran : L.range = flat C.y)
    (irr : Irreducible (linearPullback L C.Q)) (G : Poly k 4) :
    G ∈ vanishingIdeal k C.pts ↔ linearPullback L C.Q ∣ linearPullback L G := by
  let I := Ideal.span {linearPullback L C.Q}
  have pr : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  rw [C.param ran,←Ideal.mem_span_singleton]
  change _ ↔ linearPullback L G ∈ I
  conv_rhs => rw [← IsPrime.vanishingIdeal_zeroLocus (K:=k) I]
  constructor
  · intro h z hz
    exact (eval_linearPullback ..).trans (h _ ⟨z,hz,rfl⟩)
  · rintro h _ ⟨z,hz,rfl⟩
    exact (eval_linearPullback ..).symm.trans (h z hz)

theorem prime : (vanishingIdeal k C.pts).IsPrime := by
  obtain ⟨L,_,ran,irr⟩ := C.coord
  refine ⟨?_,?_⟩
  · intro top
    have one : (1 : Poly k 4) ∈ vanishingIdeal k C.pts := top ▸ Submodule.mem_top
    rw [C.idealTest ran irr,map_one] at one
    exact irr.not_isUnit (isUnit_of_dvd_one one)
  intro P Q h
  rw [C.idealTest ran irr,map_mul] at h
  rw [C.idealTest ran irr,C.idealTest ran irr]
  exact irr.prime.dvd_or_dvd h

theorem dim : affineDim C.pts = 2 := by
  obtain ⟨L,inj,ran,irr⟩ := C.coord
  obtain ⟨R,inv⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have rl (v) : R (L v) = v := DFunLike.congr_fun inv v
  let I := Ideal.span {linearPullback L C.Q}
  have h := homogeneous_linearPullback L C.hom
  have pr := projectiveIdeal_of_irreducibleForm h irr (by decide)
  have : I.IsPrime := pr.2.1
  have size : affineDim (zeroLocus k I) = 2 := by
    rw [affineDim,IsPrime.vanishingIdeal_zeroLocus,coneDimension_of_dimDegree I pr
      (hypersurface_dimDegree h irr.ne_zero (by decide))]
    norm_num
  rw [C.param ran,←size]
  refine le_antisymm (linearImage_dimension_le _ _ R L ?_ ?_)
    (linearImage_dimension_le _ _ L R (fun v hv ↦ ⟨v,hv,rfl⟩) (fun v _ ↦ rl v))
  · rintro _ ⟨v,hv,rfl⟩
    rwa [rl]
  · rintro _ ⟨v,hv,rfl⟩
    rw [rl]

end PlaneCurve

end DimensionGrowth.SharpTest

