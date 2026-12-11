/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointReductionTests
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Scaling a displacement in the complete homogenized midpoint intersection of the polar pencil
estimates in singular codimension four. Only the original point coordinates scale; the
homogenizing coordinate stays fixed, including at infinity. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private def midpointDilation (a : k) : Vec k (n+1) →ₗ[k] Vec k (n+1) :=
  LinearMap.pi fun i ↦ (if i.val<n then a else 1) • LinearMap.proj i

private theorem midpointDilation_inverse {a : k} (ha : a ≠ 0) (x : Vec k (n+1)) :
    midpointDilation a⁻¹ (midpointDilation a x) = x := by
  funext i
  change (if i.val<n then a⁻¹ else 1)*((if i.val<n then a else 1)*x i) = x i
  split <;> simp_all

private theorem midpoint_pullback [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (h : Vec k n) (a : k) :
    (fun i ↦ linearPullback (midpointDilation a) (midpoint F (a • h) i)) =
      fun i ↦ C (a^3) * midpoint F h i := by
  funext i
  apply MvPolynomial.funext
  intro x
  let y := x ∘ (Fin.castAdd 1 : Fin n → Fin (n+1))
  let L := midpointDilation (n:=n) a
  have front : L x ∘ Fin.castAdd 1 = a • y := by
    funext j
    change (if j.val<n then a else 1)*y j = a*y j
    simp [j.isLt]
  have last : L x (Fin.last n)=x (Fin.last n) := by
    change (if n<n then a else 1)*_ = _
    simp
  have polarScale (z : Vec k n) : eval z (polar F (a • h)) = a*eval z (polar F h) := by
    simp [polar,smul_eq_C_mul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have linScale : eval (a • y) (linForm (fun j ↦ eval (a • h) (pderiv j F)/4)) =
      a^3 * eval y (linForm (fun j ↦ eval h (pderiv j F)/4)) := by
    simp only [linForm,map_sum,map_mul,eval_C,eval_X,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(show (pderiv j F).IsHomogeneous 2 from hom.pderiv).eval_smul]
    ring
  rw [eval_linearPullback,map_mul,eval_C]
  change eval (L x) _ = _
  fin_cases i
  · change eval (L x) (rename _ (polar F (a • h)) + C (eval (a • h) F/4)*X (Fin.last n)^2) =
      a^3*eval x (rename _ (polar F h) + C (eval h F/4)*X (Fin.last n)^2)
    simp only [map_add,map_mul,eval_rename,eval_C,map_pow,eval_X,front,last,polarScale,
      (cubicPolar_homogeneous hom h).eval_smul,hom.eval_smul]
    change a*(a^2*eval y (polar F h)) + a^3*eval h F/4*x (Fin.last n)^2 =
      a^3*(eval y (polar F h) + eval h F/4*x (Fin.last n)^2)
    ring
  · change eval (L x) (rename _ F + rename _ (linForm (fun j ↦ eval (a • h) (pderiv j F)/4))*X (Fin.last n)^2) =
      a^3*eval x (rename _ F + rename _ (linForm (fun j ↦ eval h (pderiv j F)/4))*X (Fin.last n)^2)
    simp only [map_add,map_mul,eval_rename,map_pow,eval_X,front,last,hom.eval_smul,linScale]
    change a^3*eval y F + (a^3*_)*x (Fin.last n)^2 = a^3*(eval y F + _*x (Fin.last n)^2)
    ring

private theorem singularCI_pullback_mem {m r : ℕ} (P : Fin r → Poly k n)
    (L : Vec k m →ₗ[k] Vec k n) (x : Vec k m) (hx : L x ∈ singularCI P) :
    x ∈ singularCI (fun i ↦ linearPullback L (P i)) := by
  refine ⟨fun i ↦ (eval_linearPullback ..).trans (hx.1 i),?_⟩
  have jac : jacobian (fun i ↦ linearPullback L (P i)) x = jacobian P (L x) * L.toMatrix' := by
    ext i j
    exact gradientAt_linearPullback L (P i) x j
  rw [jac]
  exact (rank_mul_le_left ..).trans_lt hx.2

private theorem midpointSingular_dilation [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {a : k} (na : a ≠ 0) (h : Vec k n) (x : Vec k (n+1)) (hx : x ∈ singularCI (midpoint F h)) :
    midpointDilation a x ∈ singularCI (midpoint F (a • h)) := by
  have inv := midpointDilation_inverse na x
  have mem := singularCI_pullback_mem (midpoint F h) (midpointDilation a⁻¹) (midpointDilation a x) (by rwa [inv])
  have eq := midpoint_pullback hom (a • h) a⁻¹
  rw [inv_smul_smul₀ na] at eq
  rwa [eq,singularCI_commonScalar (pow_ne_zero 3 (inv_ne_zero na))] at mem

/-- Nonzero rescaling of the displacement preserves the dimension of
the entire midpoint singular cone. -/
theorem midpointShift_dimension_smul [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {a : k} (na : a ≠ 0) (h : Vec k n) :
    affineDim (singularCI (midpoint F (a • h))) = affineDim (singularCI (midpoint F h)) := by
  have le (s : k) (ns : s ≠ 0) (v : Vec k n) : affineDim (singularCI (midpoint F v)) ≤
      affineDim (singularCI (midpoint F (s • v))) :=
    linearImage_dimension_le _ _ (midpointDilation s) (midpointDilation s⁻¹)
      (midpointSingular_dilation hom ns v) (fun x _ ↦ midpointDilation_inverse ns x)
  exact le_antisymm (by simpa only [inv_smul_smul₀ na] using le a⁻¹ (inv_ne_zero na) (a • h)) (le a na h)

/-- Every exceptional-direction threshold in the polar pencil estimates in singular codimension
four is invariant under nonzero rescaling of the original displacement. -/
theorem exceptionalT_smul_iff [Infinite k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {a : k} (na : a ≠ 0) (h : Vec k n) (b : ℕ) :
    a • h ∈ exceptionalT F b ↔ h ∈ exceptionalT F b := by
  change eval (a • h) F=0 ∧ _ ↔ eval h F=0 ∧ _
  rw [hom.eval_smul,midpointShift_dimension_smul hom na]
  simp [na]

end DimensionGrowth
