/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DoubleSpace
public import DimensionGrowth.Sharp.LinearDivisors
public import DimensionGrowth.Sharp.ProperSurface
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.Tactic

/-! In a hyperplane through the singular space all zeros outside that
space belong to a single linear divisor. A nonvertex difference forces
the entire hyperplane to be a factor of its polar. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.SharpDouble
variable {k : Type} [Field k] {m : ℕ}

theorem generates {S W : Submodule k (Vec k (m+3))} (dim : finrank k S = m+1)
    (rank : finrank k W = m+2) (sub : S ≤ W) {x} (hx : x ∈ W) (out : x ∉ S) :
    (k ∙ x) ⊔ S = W := by
  have inc : (k ∙ x) ⊔ S ≤ W := sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)) sub
  have lt : S < (k ∙ x) ⊔ S := lt_of_le_of_ne le_sup_right fun eq ↦
    out (eq.ge (show x ∈ (k ∙ x) ⊔ S from Submodule.mem_sup.mpr ⟨x,Submodule.mem_span_singleton_self _,0,S.zero_mem,add_zero _⟩))
  have a := Submodule.finrank_lt_finrank_of_lt lt
  have b := Submodule.finrank_mono inc
  exact Submodule.eq_of_le_of_finrank_eq inc (by omega)

variable [CharZero k] {F : Poly k (m+3)} {S : Submodule k (Vec k (m+3))}

theorem slopeDivisor (geo : geoForm 3 F) (dim : finrank k S = m+1)
    (sing : (S:Set _) ⊆ singularCone F)
    {W : Submodule k (Vec k (m+3))} (rank : finrank k W = m+2) (sub : S ≤ W)
    {x} (hx : x ∈ W) (out : x ∉ S) (zero : eval x F = 0) :
    ∃ U ∈ linearDivisors F, U ≤ W ∧ ∀ y ∈ W, y ∉ S → eval y F = 0 → y ∈ U := by
  let A := dotProductEquiv k _ (gradientAt F x)
  have eq (v) : A v = eval x (polar F v) := by
    change gradientAt F x ⬝ᵥ v = _
    rw [dotProduct_comm]
    simp [dotProduct,gradientAt,polar,smul_eq_C_mul]
  have ax : A x = 0 := by
    have h := cubic_add_polars geo.1 x x
    rw [←two_smul k x,geo.1.eval_smul,zero] at h
    rw [eq]
    linear_combination -h / 2
  have formula (a : k) (s) (hs : s ∈ S) :
      eval (a • x + s) F = a^2 * A (a • x + s) := by
    rw [cubic_add_polars geo.1,geo.1.eval_smul,zero,(sing hs).1,vanish (sing hs),
      (cubicPolar_homogeneous geo.1 s).eval_smul,map_add,map_smul,ax,eq s]
    simp
  let U := W ⊓ A.ker
  have span := generates dim rank sub hx out
  have van (y) (hy : y ∈ U) : eval y F = 0 := by
    obtain ⟨v,hv,s,hs,rfl⟩ := Submodule.mem_sup.mp (span.ge hy.1)
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [formula a s hs,show A _ = 0 from hy.2,mul_zero]
  have lt : U < W := lt_of_le_of_ne inf_le_left (by
    intro e
    obtain ⟨y,hy,nz⟩ := SharpQuartic.properHyperplane F geo (by decide) W rank
    exact nz (baseSpace_vanishesOn W F (e ▸ van) y hy))
  have lo := Submodule.finrank_lt_finrank_of_lt lt
  let D := A.domRestrict W
  have p : finrank k D.range + finrank k D.ker = finrank k W := D.finrank_range_add_finrank_ker
  have q : finrank k D.range ≤ 1 := D.range.finrank_le.trans_eq (finrank_self k)
  have r : finrank k D.ker = finrank k U := by
    rw [←Submodule.finrank_map_subtype_eq W]
    have ident : D.ker.map W.subtype = U := by
      ext v
      exact ⟨by rintro ⟨u,h,rfl⟩;exact ⟨u.property,h⟩,fun h ↦ ⟨⟨v,h.1⟩,h.2,rfl⟩⟩
    rw [ident]
  refine ⟨U,⟨by omega,van⟩,inf_le_left,?_⟩
  intro y hy no pt
  refine ⟨hy,?_⟩
  obtain ⟨v,hv,s,hs,rfl⟩ := Submodule.mem_sup.mp (span.ge hy)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have na : a ≠ 0 := fun e ↦ no (by simpa [e] using hs)
  rw [formula a s hs] at pt
  exact (mul_eq_zero.mp pt).resolve_left (pow_ne_zero _ na)

theorem polarWall (hom : F.IsHomogeneous 3) (dim : finrank k S = m+1)
    (sing : (S:Set _) ⊆ singularCone F) (M : Pencil F S)
    {W : Submodule k (Vec k (m+3))} (rank : finrank k W = m+2) (sub : S ≤ W)
    {x h} (hx : x ∈ W) (out : x ∉ S) (zero : eval x F = 0)
    (inside : h ∈ S) (pt : eval (x+h) F = 0) : ∀ y ∈ W, eval y (polar F h) = 0 := by
  rw [cubic_add_polars hom,zero,(sing inside).1,vanish (sing inside)] at pt
  simp only [add_zero,zero_add] at pt
  intro y hy
  obtain ⟨v,hv,s,hs,rfl⟩ := Submodule.mem_sup.mp ((generates dim rank sub hx out).ge hy)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have val := M.diag hom inside (a • x + s)
  have ls : M.L s = 0 := LinearMap.mem_ker.mp (M.ker.ge hs)
  rw [map_add,ls,add_zero,←M.diag hom inside,(cubicPolar_homogeneous hom h).eval_smul a,
    pt,mul_zero,mul_zero] at val
  exact (mul_eq_zero.mp val).resolve_left (by norm_num)

end DimensionGrowth.SharpDouble
