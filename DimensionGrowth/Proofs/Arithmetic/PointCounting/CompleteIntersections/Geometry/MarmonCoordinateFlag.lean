/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonAmbientFrobenius
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
import Mathlib.Logic.Equiv.Fin.Basic

/-! The coordinate hyperplane over the original field and its affine complement. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (K : Type) [Field K] (n : ℕ)
local notation "G" m:arg => homogeneousSubmodule (Fin (m+1)) K
local notation "P" m:arg => AlgebraicGeometry.Proj (G m)
local notation "values" => (fun j : Fin (n+2) ↦ Fin.cases (motive := fun _ ↦ Poly K (n+1)) 0 MvPolynomial.X j)

private def hyperplaneProjection : (G (n+1)) →+*ᵍ (G n) where
  __ := (aeval (R := K) (values)).toRingHom
  map_mem {d f} hf := by
    have hh (j : Fin (n+2)) : IsHomogeneous ((values) j : Poly K (n+1)) 1 := by
      cases j using Fin.cases with
      | zero => exact isHomogeneous_zero ..
      | succ j => exact isHomogeneous_X K j
    exact (one_mul d) ▸ ((show f.IsHomogeneous d from hf).aeval _ hh)

private def hyperplaneVariables : (G n) →+*ᵍ (G (n+1)) where
  __ := (rename (R := K) Fin.succ).toRingHom
  map_mem {d f} hf := (show f.IsHomogeneous d from hf).rename_isHomogeneous

private theorem hyperplaneProjection_split :
    (hyperplaneProjection K n).comp (hyperplaneVariables K n) = GradedRingHom.id (G n) := by
  apply GradedRingHom.ext
  have h : (aeval (R := K) (values)).comp (rename (R := K) Fin.succ) = AlgHom.id K _ := by ext j; simp
  intro f
  exact DFunLike.congr_fun h f

private theorem hyperplaneProjection_surjective : Function.Surjective (hyperplaneProjection K n) :=
  fun f ↦ ⟨hyperplaneVariables K n f, DFunLike.congr_fun (hyperplaneProjection_split K n) f⟩

/-- The inclusion is defined on homogeneous coordinates by inserting a zero. -/
def coordinateHyperplane : P n ⟶ P (n+1) :=
  Proj.map (hyperplaneProjection K n) (Proj.irrelevant_le_map_of_surjective _ (hyperplaneProjection_surjective K n))

instance : IsClosedImmersion (coordinateHyperplane K n) :=
  Proj.isClosedImmersion_map_of_surjective (f := hyperplaneProjection K n) _ (hyperplaneProjection_surjective K n)

/-- The image contains precisely the homogeneous primes containing the first coordinate. -/
theorem coordinateHyperplane_range (p : ProjectiveSpectrum (G (n+1))) :
    p ∈ Set.range (coordinateHyperplane K n) ↔ (X 0 : Poly K (n+2)) ∈ p.asHomogeneousIdeal := by
  constructor
  · rintro ⟨z,rfl⟩
    change (aeval (R := K) (values)) (X 0) ∈ z.asHomogeneousIdeal
    simp
  · intro hzero
    let J := p.asHomogeneousIdeal.comap (hyperplaneVariables K n)
    let q : ProjectiveSpectrum (G n) :=
      { asHomogeneousIdeal := J
        isPrime := Ideal.comap_isPrime _ _
        not_irrelevant_le := by
          intro h
          apply p.not_irrelevant_le
          apply (Stacks.AlgebraicGeometry.SegreChartProduct.irrelevant_le_span_X K (Fin (n+2))).trans
          apply Ideal.span_le.mpr
          rintro _ ⟨j,rfl⟩
          cases j using Fin.cases with
          | zero => exact hzero
          | succ j =>
            have mem := h (HomogeneousIdeal.mem_irrelevant_of_mem (G n) Nat.one_pos (isHomogeneous_X K j))
            change rename (R := K) Fin.succ (X j) ∈ p.asHomogeneousIdeal at mem
            simpa using mem }
    let mk := Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal
    have compat : (mk.comp (hyperplaneVariables K n).toRingHom).comp (hyperplaneProjection K n).toRingHom = mk := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [hyperplaneProjection,hyperplaneVariables]
      · intro j
        cases j using Fin.cases with
        | zero => simp [hyperplaneProjection,hyperplaneVariables,mk,Ideal.Quotient.eq_zero_iff_mem.mpr hzero]
        | succ j => simp [hyperplaneProjection,hyperplaneVariables]
    refine ⟨q,ProjectiveSpectrum.ext ?_⟩
    ext f
    change hyperplaneVariables K n (hyperplaneProjection K n f) ∈ p.asHomogeneousIdeal.toIdeal ↔ f ∈ p.asHomogeneousIdeal.toIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    exact (congrArg (· = 0) (DFunLike.congr_fun compat f)).to_iff

section Frobenius
variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
private theorem coordinateHyperplane_conjugation (σ : Alg k ≃ₐ[k] Alg k) :
    ambientConjugation (n := n+1) σ ≫ coordinateHyperplane (Alg k) n =
      coordinateHyperplane (Alg k) n ≫ ambientConjugation (n := n+2) σ := by
  unfold ambientConjugation coordinateHyperplane
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1
  apply GradedRingHom.ext
  intro f
  let u := hyperplaneProjection (Alg k) n
  let a := conjugatePolynomials (n := n+1) σ.symm
  let b := conjugatePolynomials (n := n+2) σ.symm
  have h : a.toRingHom.comp u.toRingHom = u.toRingHom.comp b.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [a,b,u,hyperplaneProjection,conjugatePolynomials]
    · intro j
      cases j using Fin.cases with
      | zero => simp [a,b,u,hyperplaneProjection,conjugatePolynomials]
      | succ j => simp [a,b,u,hyperplaneProjection,conjugatePolynomials]
  exact DFunLike.congr_fun h f

/-- The standard hyperplane inclusion commutes with the two finite-field
geometric Frobenius endomorphisms as morphisms, in all dimensions. -/
theorem coordinateHyperplane_frobenius (p q : ℕ) [Fact p.Prime] [CharP k p] :
    ambientGeometricFrobenius (k := k) n p q ≫ coordinateHyperplane (Alg k) n =
      coordinateHyperplane (Alg k) n ≫ ambientGeometricFrobenius (k := k) (n+1) p q := by
  unfold ambientGeometricFrobenius
  rw [Category.assoc, EtaleSiteComparison.absolutePower_naturality,
    ← Category.assoc, coordinateHyperplane_conjugation, Category.assoc]
end Frobenius

end DimensionGrowth.Marmon
