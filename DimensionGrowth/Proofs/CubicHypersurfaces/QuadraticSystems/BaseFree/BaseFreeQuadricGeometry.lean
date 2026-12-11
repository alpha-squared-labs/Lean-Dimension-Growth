/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.QuadraticLevelDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.BoundaryGeneration
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Nullstellensatz

/-! Finite affine quadratic maps and their closed image cones for the count for six base-free
quaternary quadrics. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.NormalForms

variable {k : Type} [Field k] {t f : ℕ}

theorem quadraticValue_scale (M : NormalForms k t f) (x : Vec k t) (a : k) :
    M.mapValue (a • x) = a^2 • M.mapValue x := funext fun i ↦ (M.quadratic i).eval_smul a x

theorem quadraticValue_origin (M : NormalForms k t f) : M.mapValue 0=0 := by
  simpa only [zero_smul,zero_pow (by decide : 2≠0)] using M.quadraticValue_scale 0 0

/-- No common projective zero is equivalent to having only the origin
in the affine zero fibre. -/
theorem baseFree_zeroFibre (M : NormalForms k t f) (free : M.base = ∅) : M.fiber 0 = {0} := by
  ext x
  change M.mapValue x=0 ↔ x=0
  refine ⟨fun zero ↦ ?_, fun eq ↦ eq ▸ M.quadraticValue_origin⟩
  by_contra nx
  let P := Projectivization.mk k x nx
  obtain ⟨s,hs⟩ := Projectivization.exists_smul_eq_mk_rep k x nx
  have rep : (s:k) • x = P.rep := hs
  have mem : P ∈ M.base := by
    change M.mapValue P.rep=0
    rw [←rep,M.quadraticValue_scale,zero,smul_zero]
  exact (free ▸ mem : P∈(∅ : Set (Point k t)))

variable [IsAlgClosed k]

/-- With empty base, every affine level over the algebraically closed
field is finite, including exceptional and empty levels. -/
theorem baseFree_fibre_finite (M : NormalForms k t f) (free : M.base=∅) (y : Vec k f) :
    (M.fiber y).Finite := by
  have dim := normalForms_fiber_dimension_le_zero M y
  rw [M.baseFree_zeroFibre free] at dim
  exact fourPolar_finite_of_dimZero _ (dimAtMost_of_affineDim_le _
    (dim.trans (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton _)))))

/-- The affine map is finite over its actual coordinate image. -/
theorem baseFree_finiteAlgebra (M : NormalForms k t f) (free : M.base=∅) :
    Module.Finite (aeval (R:=k) M.outputs).range (Poly k t) := by
  classical
  let J : Ideal (Poly k t) := Ideal.span (Set.range M.outputs)
  have powers (i : Fin t) : ∃ e : ℕ, X i ^ e ∈ J := by
    change X i ∈ J.radical
    rw [← vanishingIdeal_zeroLocus_eq_radical (K:=k)]
    intro x hx
    have eq : M.mapValue x=0 := funext fun j ↦ hx _ (Ideal.subset_span (Set.mem_range_self j))
    have zero : x=0 := (M.baseFree_zeroFibre free ▸ (show x ∈ M.fiber 0 from eq) : x∈({0} : Set (Vec k t)))
    simp [zero]
  obtain ⟨D,high⟩ := highPieces_of_coordinatePowers J powers
  let B := (aeval (R:=k) M.outputs).range
  let U := restrictTotalDegree (Fin t) k (D+2)
  let W := Submodule.span B (U : Set (Poly k t))
  have fg : W.FG := (Module.Finite.iff_fg.mp (inferInstance : Module.Finite k U)).span
  have gen i : M.outputs i ∈ B := ⟨X i,aeval_X ..⟩
  have piece (d : ℕ) (g : Poly k t) (hom : g.IsHomogeneous d) : g ∈ W := by
    induction d using Nat.strong_induction_on generalizing g with
    | ind d ih =>
      by_cases small : d≤D+2
      · exact Submodule.subset_span ((mem_restrictTotalDegree _ _ _).mpr (hom.totalDegree_le.trans small))
      obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp (high d (by omega) g hom)
      have eq := congrArg (homogeneousComponent d) ha
      rw [homogeneousComponent_eq_self hom,map_sum] at eq
      have term i : homogeneousComponent d (a i * M.outputs i) = homogeneousComponent (d-2) (a i)*M.outputs i :=
        weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right (M.quadratic i) (by omega)
      rw [←eq]
      apply W.sum_mem
      intro i _
      rw [term,mul_comm]
      exact W.smul_mem (⟨_,gen i⟩ : B) (ih (d-2) (by omega) _ (homogeneousComponent_isHomogeneous _ _))
  have top : W=⊤ := top_unique (by
    intro g _
    rw [← sum_homogeneousComponent g]
    exact W.sum_mem fun d _ ↦ piece d _ (homogeneousComponent_isHomogeneous _ _))
  exact ⟨top ▸ fg⟩

/-- The image of the affine map is the full closed cone of its kernel,
including the values on the boundary. Its dimension is the normal rank. -/
theorem baseFree_imageCone (M : NormalForms k t f) (free : M.base=∅) :
    closedCone (Set.range M.mapValue) ∧ affineDim (Set.range M.mapValue)=t := by
  let ψ := aeval (R:=k) M.outputs
  let P := RingHom.ker ψ.toRingHom
  let _ : P.IsPrime := RingHom.ker_isPrime _
  let _ : Module.Finite ψ.range (Poly k t) := M.baseFree_finiteAlgebra free
  let _ : Algebra.IsIntegral ψ.range (Poly k t) := Algebra.IsIntegral.of_finite _ _
  let _ := (faithfulSMul_iff_algebraMap_injective ψ.range (Poly k t)).mpr
    (show Function.Injective (algebraMap ψ.range (Poly k t)) from Subtype.val_injective)
  have image : Set.range M.mapValue = zeroLocus k P := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩ g hg
      change aeval (R:=k) (fun j ↦ aeval (R:=k) x (M.outputs j)) g=0
      rw [← comp_aeval_apply,show aeval M.outputs g=0 from hg,map_zero]
    · intro hy
      let e := Ideal.quotientKerEquivRange ψ
      let ybar := Ideal.Quotient.liftₐ P (aeval (R:=k) y) hy
      let v := ybar.comp e.symm.toAlgHom
      have val (g) : v (ψ.rangeRestrict g)=aeval y g := by
        have rep : e.symm (ψ.rangeRestrict g)=Ideal.Quotient.mk P g := e.injective (by rw [e.apply_symm_apply]; rfl)
        change ybar (e.symm _) = _
        rw [rep]; rfl
      obtain ⟨p,agree⟩ := lift_projection_point ψ.range v
      let x (i : Fin t) := p (X i)
      have eq : aeval (R:=k) x=p := by ext i; simp [x]
      refine ⟨x,funext fun i ↦ ?_⟩
      change aeval (R:=k) x (M.outputs i) = y i
      rw [eq]
      have h := (agree (ψ.rangeRestrict (X i))).trans ((val _).trans (aeval_X y i))
      change p (aeval M.outputs (X i))=y i at h
      simpa only [aeval_X] using h
  have ideal : vanishingIdeal k (Set.range M.mapValue)=P := image ▸ IsPrime.vanishingIdeal_zeroLocus P
  refine ⟨⟨by change zeroLocus k _=_; rw [ideal,←image],?_⟩,?_⟩
  · rintro c _ ⟨x,rfl⟩
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0<2)
    exact ⟨s • x,hs ▸ M.quadraticValue_scale x s⟩
  · rw [affineDim,ideal]
    change ringKrullDim (Poly k f ⧸ RingHom.ker ψ)=_
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange ψ).toRingEquiv,
      ← dimension_eq_of_integral_extension (R:=ψ.range) (A:=Poly k t),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]

end DimensionGrowth.NormalForms
