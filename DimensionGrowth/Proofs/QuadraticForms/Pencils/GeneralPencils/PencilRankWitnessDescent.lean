/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import DimensionGrowth.Models
import Mathlib.Algebra.MvPolynomial.Funext

/-! A nonzero minor of a binary matrix pencil has a ground-field witness
when its degree is at most the cardinality of the ground field. -/
public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.Pencil
variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}

/-- A homogeneous minor nonzero over an extension takes a nonzero value
at a ground-field direction, including over finite fields. -/
theorem rankWitness_of_extension (P : Pencil k n) (r : ℕ) (size : (r : Cardinal)≤Cardinal.mk k)
    (t : Vec E 2) (witness : r≤(t 0 • P.M₀.map (algebraMap k E)+t 1 • P.M₁.map (algebraMap k E)).rank) :
    ∃ s : Vec k 2,r≤(P.matrix s).rank := by
  let ι := algebraMap k E
  obtain ⟨a,b,nz⟩ := (flagFrame_rank_iff_minor _ r).mp witness
  let M : Mat (Poly k 2) r := fun i j ↦
    MvPolynomial.C (P.M₀ (a i) (b j))*X 0+MvPolynomial.C (P.M₁ (a i) (b j))*X 1
  have hom : M.det.IsHomogeneous r := detHom M (fun i j ↦
    (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _))
  have changeField {L : Type} [Field L] (φ : k →+* L) (s : Vec L 2) :
      (eval₂Hom φ s) M.det=((s 0 • P.M₀.map φ+s 1 • P.M₁.map φ).submatrix a b).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change eval₂Hom φ s (M i j)=s 0*φ (P.M₀ (a i) (b j))+s 1*φ (P.M₁ (a i) (b j))
    simp [M,mul_comm]
  by_contra! low
  have zero := hom.eq_zero_of_forall_eval_eq_zero_of_le_card (fun s ↦ by
    have small := mt ((flagFrame_rank_iff_minor (P.matrix s) r).mpr) (low s).not_ge
    have vanish : ((P.matrix s).submatrix a b).det=0 := by
      by_contra h
      exact small ⟨a,b,h⟩
    change eval₂Hom (RingHom.id k) s M.det=0
    rw [changeField]
    exact vanish) size
  exact nz (by rw [←changeField ι t,zero,map_zero])

end DimensionGrowth.Pencil
