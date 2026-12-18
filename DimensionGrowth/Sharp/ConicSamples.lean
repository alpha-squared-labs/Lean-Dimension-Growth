/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.RestrictedPencilSampleHeight
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankThreeConic
import Mathlib.Tactic

/-! Sample the polarizations of the Chow equation on lines through
four fixed points. On the conic plane the four matrices are proportional
to the same nondegenerate form, with factors the squares of the normal. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Height
namespace DimensionGrowth.SharpConic
variable {K : Type} [Field K]

def unitVec (i : Fin 4) : Vec K 4 := Pi.single i 1

def test (i : Fin 4) (x : Vec K 4) : Poly K 6 →ₗ[K] K :=
  (aeval (R:=K) (pluckerSix (unitVec i) x)).toLinearMap

def probe (i j l : Fin 4) : Poly K 6 →ₗ[K] K :=
  test i (unitVec j + unitVec l) - test i (unitVec j) - test i (unitVec l)

def samples (Ψ : Poly K 6) (i : Fin 4) : Mat K 4 := Matrix.of fun j l ↦ probe i j l Ψ

theorem price (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ Ψ : Poly K 6, Ψ.IsHomogeneous 2 →
    mulHeight (fun t : Fin 4 × Fin 4 × Fin 4 ↦ samples Ψ t.1 t.2.1 t.2.2) ≤ C * coeffHeight Ψ := by
  obtain ⟨C,h,b⟩ := fixedPolynomialFunctionals_height
    (fun t : Fin 4 × Fin 4 × Fin 4 ↦ probe (K:=K) t.1 t.2.1 t.2.2) 2
  exact ⟨C,h,fun Ψ hom ↦ b Ψ hom.totalDegree_le⟩

def restrictMap (y : Vec K 4) (i : Fin 4) : Vec K 4 →ₗ[K] Vec K 4 :=
  y i • LinearMap.id - (dotProductEquiv K _ y).smulRight (unitVec i)

def represents (y : Vec K 4) (Q : Poly K 4) (Ψ : Poly K 6) : Prop :=
  ∀ v w, eval (pluckerSix v w) Ψ = eval (dot y v • w - dot y w • v) Q

theorem onPlane [CharZero K] {y : Vec K 4} {Q : Poly K 4} {Ψ : Poly K 6}
    (val : represents y Q Ψ) (A : Mat K 4) (sym : A.IsSymm)
    (diag : ∀ x, x ⬝ᵥ A *ᵥ x = 2*eval x Q) (i : Fin 4)
    (x z : Vec K 4) (hx : dot y x = 0) (hz : dot y z = 0) :
    x ⬝ᵥ samples Ψ i *ᵥ z = y i ^ 2 * (x ⬝ᵥ A *ᵥ z) := by
  let L := restrictMap y i
  let B := A.toBilin'
  have s : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr sym
  have pair (v w) : B v w = v ⬝ᵥ A *ᵥ w := Matrix.toBilin'_apply' ..
  have t (u) : test i u Ψ = eval (L u) Q := by
    have e : dot y (unitVec (K:=K) i) = y i := by simp [dot,unitVec,Pi.single_apply,mul_ite]
    change aeval _ Ψ = _
    rw [aeval_eq_eval,val _ _,e]
    rfl
  have block (u) : B u u = 2*eval u Q := (pair u u).trans (diag u)
  have eq : samples Ψ i = L.toMatrix'ᵀ * A * L.toMatrix' := by
    ext j l
    have h := block (L (unitVec j) + L (unitVec l))
    simp only [map_add,LinearMap.add_apply,map_add,map_add,s.eq (L (unitVec l)) (L (unitVec j)),
      block] at h
    change probe i j l Ψ = _
    rw [probe,LinearMap.sub_apply,LinearMap.sub_apply,t,t,t,map_add]
    have e : (L.toMatrix'ᵀ * A * L.toMatrix') j l = B (L (unitVec j)) (L (unitVec l)) := by
      rw [pair,Matrix.mul_assoc,Matrix.mul_apply]
      simp [LinearMap.toMatrix'_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,unitVec]
    rw [e]
    linear_combination -h / 2
  have action (w : Vec K 4) (h : dot y w = 0) : L w = y i • w := by
    change y i • w - dot y w • unitVec i = _
    rw [h,zero_smul,sub_zero]
  rw [eq,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,dotProduct_mulVec,
    vecMul_transpose,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,action x hx,action z hz,
    Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

end DimensionGrowth.SharpConic
