/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceChart
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.IrreducibleLinearSection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Homogenization of an arbitrary-degree affine equation in the
coordinates [x-a : l]. The chosen equation has value f(a) at the
affine origin and leading form l^d f_d at infinity. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Write the homogenizing variable last, with translation and dilation
in the affine coordinates. -/
def dilatedHomogenization (f : Poly k n) (d : ℕ) (l : k) (a : Vec k n) : Poly k (n+1) :=
  linearPullback ((LinearMap.proj ((0 : Fin 1).natAdd n)).vecCons (scaledChartMap l a)) (homogenized f d)

theorem dilatedHomogenization_homogeneous (f : Poly k n) (d : ℕ) (l : k) (a : Vec k n) :
    (dilatedHomogenization f d l a).IsHomogeneous d :=
  homogeneous_linearPullback _ (homogenized_homogeneous ..)

theorem dilatedHomogenization_eval (f : Poly k n) (d : ℕ) (l : k) (a z : Vec k n) (h : k) :
    eval (Fin.append z (fun _ : Fin 1 ↦ h)) (dilatedHomogenization f d l a) =
      eval (Fin.cons h (l • z+h • a)) (homogenized f d) := by
  rw [dilatedHomogenization,eval_linearPullback]
  apply congrArg (fun y : Vec k (n+1) ↦ eval y (homogenized f d))
  funext i
  cases i using Fin.cases with
  | zero => simp [LinearMap.vecCons,Fin.append_right]
  | succ j => simp [LinearMap.vecCons,scaledChartMap,Fin.append_left,Fin.append_right,mul_comm]

theorem dilatedHomogenization_boundary [Infinite k] (f : Poly k n) (d : ℕ) (l : k) (a : Vec k n) :
    freezeTrailing (0 : Vec k 1) (dilatedHomogenization f d l a) = C (l^d)*homogeneousComponent d f := by
  apply MvPolynomial.funext
  intro z
  rw [eval_freezeTrailing,show (0 : Vec k 1)=(fun _ ↦ 0) from rfl,dilatedHomogenization_eval,
    zero_smul,add_zero,homogenized_atZero,(homogeneousComponent_mem d f).eval_smul,map_mul,eval_C]

theorem dilatedHomogenization_geo [Infinite k] {f : Poly k n} {d : ℕ}
    (top : geoForm d (homogeneousComponent d f)) {l : k} (nl : l≠0) (a : Vec k n) :
    geoForm d (dilatedHomogenization f d l a) := by
  let E := Alg k
  let J : Vec E n →ₗ[E] Vec E (n+1) := {
    toFun := fun x ↦ Fin.append x 0
    map_add' := fun x y ↦ by funext i; cases i using Fin.addCases <;> simp
    map_smul' := fun t x ↦ by funext i; cases i using Fin.addCases <;> simp }
  let Q := dilatedHomogenization f d l a
  have hom := dilatedHomogenization_homogeneous f d l a
  refine ⟨hom,irreducible_of_full_degree_section J (hom.map _) ?_⟩
  have eq : linearPullback J (geometric Q)=geometric (freezeTrailing (0 : Vec k 1) Q) := by
    rw [show geometric (freezeTrailing (0 : Vec k 1) Q)=freezeTrailing (0 : Vec E 1) (geometric Q) from
      (freezeZero_map (algebraMap k E) Q).symm]
    apply MvPolynomial.funext
    intro x; rw [eval_linearPullback,eval_freezeTrailing]; rfl
  rw [eq,show Q=_ from rfl,dilatedHomogenization_boundary]
  change Irreducible (map (algebraMap k E) (C (l^d)*homogeneousComponent d f))
  rw [map_mul,map_C]
  have unit : IsUnit (C (algebraMap k E (l^d)) : Poly E n) :=
    ((map_ne_zero (algebraMap k E)).mpr (pow_ne_zero d nl)).isUnit.map C
  exact (irreducible_isUnit_mul unit).mpr top.2

theorem dilatedHomogenization_chart (f : Poly k n) {d : ℕ} (deg : f.totalDegree≤d)
    (l : k) (a x : Vec k n) :
    eval (dilationVector a x l) (dilatedHomogenization f d l a) = l^d * eval x f := by
  rw [dilationVector,dilatedHomogenization_eval,smul_sub,sub_add_cancel]
  have eq : Fin.cons l (l • x)=l • Fin.cons (1:k) x := by
    funext i; cases i using Fin.cases <;> simp
  rw [eq,(homogenized_homogeneous f d).eval_smul,homogenized_atOne f deg]

/-- Pulling a proper auxiliary cut back to the original affine chart
retains its degree and every original integral point. -/
theorem dilatedHomogenization_pullbackCut [Infinite k] {f : Poly k n} {d m : ℕ}
    {l : k} (nl : l≠0) (a : Vec k n) {P : Poly k (n+1)} (hom : P.IsHomogeneous m)
    (proper : ¬dilatedHomogenization f d l a ∣ P) :
    ∃ H : Poly k (n+1), H.IsHomogeneous m ∧ ¬dilatedHomogenization f d 1 0 ∣ H ∧
      ∀ x : Vec k n, eval (Fin.snoc x 1) H = eval (dilationVector a x l) P := by
  let L := dilationChange l a
  let J := dilationChange l⁻¹ (-(l⁻¹ • a))
  have inverse (G : Poly k (n+1)) : linearPullback J (linearPullback L G)=G := by
    apply MvPolynomial.funext
    intro y; rw [eval_linearPullback,eval_linearPullback,dilationChange_inverse nl]
  have changeForm : linearPullback L (dilatedHomogenization f d l a) =
      C (l^d)*dilatedHomogenization f d 1 0 := by
    apply MvPolynomial.funext
    intro y
    obtain ⟨z,h,rfl⟩ := dilationChart_splitLast y
    rw [eval_linearPullback,dilationChange_apply,dilatedHomogenization_eval,map_mul,eval_C,
      dilatedHomogenization_eval,smul_zero,add_zero,one_smul,smul_sub,smul_smul,sub_add_cancel]
    have eq : Fin.cons (l*h) (l • z)=l • Fin.cons h z := by
      funext i; cases i using Fin.cases <;> simp [smul_eq_mul]
    rw [eq,(homogenized_homogeneous f d).eval_smul]
  refine ⟨linearPullback L P,homogeneous_linearPullback L hom,?_,?_⟩
  · intro divides
    have unit : IsUnit (C (l^d) : Poly k (n+1)) := (pow_ne_zero d nl).isUnit.map C
    have bad : linearPullback L (dilatedHomogenization f d l a) ∣ linearPullback L P := by
      rwa [changeForm,unit.mul_left_dvd]
    exact proper (by simpa only [inverse] using map_dvd (linearPullback J) bad)
  · intro x
    rw [eval_linearPullback,←Fin.append_right_eq_snoc x (fun _ : Fin 1 ↦ (1:k)),dilationChange_apply,one_smul,mul_one]
    rfl

end DimensionGrowth
