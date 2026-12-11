/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneEtaleCohomology
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistParameterRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionHilbert

/-! The finite étale scheme used for compact cohomology represents the
same masked plane equation and sends each point to its second coordinate. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical Polynomial TensorProduct
namespace DimensionGrowth.PlanePhaseCover
variable {K : Type} [Field K] (G : Poly K 2)
set_option quotPrecheck false
local notation "A" => parameterChart G
local notation "B" => CoordinateRing G
local notation "F" => iterated K G
local notation "D" => denominator F
local notation "Q" => Ideal.Quotient.mk (Ideal.span {G})
local notation "R" => AdjoinRoot F

def toChart : B →+* A :=
  (Algebra.TensorProduct.includeRight : R →ₐ[K[X]] A).toRingHom.comp (presentation G).toRingHom

theorem toChart_phase : toChart G (coordinate G 1) = phaseOnChart G := by
  change Algebra.TensorProduct.includeRight (presentation G (coordinate G 1)) = _
  rw [presentation_phase]
  exact (Algebra.TensorProduct.includeRight : R →ₐ[K[X]] A).commutes Polynomial.X

theorem chart_localization :
    letI := (toChart G).toAlgebra
    IsLocalization.Away (Q (mask G)) A := by
  let : Algebra R A := Algebra.TensorProduct.rightAlgebra
  let : IsLocalization.Away (algebraMap K[X] R D) A :=
    IsLocalization.Away.tensorRight D (parameterBase G)
  let : Algebra B A := (toChart G).toAlgebra
  have denom : presentation G (Q (mask G)) = algebraMap K[X] R D := by
    change AdjoinRoot.mk F (iterated K (mask G)) = AdjoinRoot.of F D
    have tail : (fun _ : Fin 1 ↦ (1 : Fin 2)) = Fin.succ := by funext i; fin_cases i; rfl
    change AdjoinRoot.mk F (Polynomial.map _ (finSuccEquiv K 1 (mask G))) = _
    rw [mask,tail,projectionTail_rename,Polynomial.map_C]
    exact congrArg (AdjoinRoot.of F) ((uniqueAlgEquiv K (Fin 1)).apply_symm_apply D)
  apply IsLocalization.of_ringEquiv_left (presentation G) (M₁ := Submonoid.powers (algebraMap K[X] R D)) _ (fun _ ↦ rfl)
  rw [Submonoid.map_powers,denom]

/-- Over any field containing the coefficients, the open has one lift of
each solution precisely when its second coordinate avoids the denominator. -/
theorem chart_point_iff {L : Type} [Field L] (φ : K →+* L) (x : Vec L 2) :
    (∃! g : A →+* L, g.comp ((toChart G).comp (Q)) = eval₂Hom φ x) ↔
      x ∈ locus (map φ G) := by
  let : Algebra B A := (toChart G).toAlgebra
  let : IsLocalization.Away (Q (mask G)) A := chart_localization G
  have maskVal : eval₂Hom φ x (mask G) = ((D).map φ).eval (x 1) := by
    rw [mask, eval₂Hom_rename]
    exact (eval₂_const_uniqueAlgEquiv_symm (φ := φ)).trans (Polynomial.eval_map ..).symm
  rw [locus_baseChange, eval_map, ←maskVal]
  constructor
  · rintro ⟨g,over,_⟩
    have on : Q G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    refine ⟨?_,?_⟩
    · change eval₂Hom φ x G = 0
      rw [←over]
      simp [on]
    · rw [←over]
      exact ((IsLocalization.Away.algebraMap_isUnit (S := A) (Q (mask G))).map g).ne_zero
  rintro ⟨on,good⟩
  let v := Ideal.Quotient.lift (Ideal.span {G}) (eval₂Hom φ x) (by
    change Ideal.span {G} ≤ RingHom.ker _
    exact (Ideal.span_singleton_le_iff_mem _).mpr on)
  have unit : IsUnit (v (Q (mask G))) := isUnit_iff_ne_zero.mpr good
  let l : A →+* L := IsLocalization.Away.lift (Q (mask G)) unit
  have extQ : l.comp ((toChart G).comp (Q)) = eval₂Hom φ x :=
    RingHom.ext fun P ↦ IsLocalization.Away.lift_eq (Q (mask G)) unit (Q P)
  refine ⟨l,extQ,?_⟩
  intro g over
  apply IsLocalization.ringHom_ext (Submonoid.powers (Q (mask G)))
  apply Ideal.Quotient.ringHom_ext
  exact over.trans extQ.symm

theorem chart_point_phase {L : Type} [Field L] (φ : K →+* L) (x : Vec L 2) (g : A →+* L)
    (over : g.comp ((toChart G).comp (Q)) = eval₂Hom φ x) : g (phaseOnChart G) = x 1 := by
  rw [←toChart_phase]
  exact (DFunLike.congr_fun over (X 1)).trans (eval₂Hom_X' ..)

end DimensionGrowth.PlanePhaseCover
