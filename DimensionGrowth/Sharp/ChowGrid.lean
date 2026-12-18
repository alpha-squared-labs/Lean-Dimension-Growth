/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicGrid
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d r : ℕ}
variable {e : Fin (r+1) ≃ ConicTestGrid}

theorem PlaneCurve.gridProportional (C D : PlaneCurve k) (e : Fin (r+1) ≃ ConicTestGrid)
    (h : C.pts = D.pts) : ∃ c : k, c ≠ 0 ∧ C.grid e = c • D.grid e := by
  obtain ⟨L,_,ran,irr⟩ := D.coord
  have agree (v w : Vec k 4) : eval (pluckerSix v w) C.form = 0 ↔
      eval (dot D.y v • w - dot D.y w • v) D.Q = 0 := by
    by_cases ind : LinearIndependent k ![v,w]
    · rw [C.value,planeQuadric_line_incidence _ _ C.hom v w ind,
        planeQuadric_line_incidence _ _ D.hom v w ind]
      change (∃ x ∈ C.pts, x ≠ 0 ∧ x ∈ Submodule.span k {v,w}) ↔
        (∃ x ∈ D.pts, x ≠ 0 ∧ x ∈ Submodule.span k {v,w})
      rw [h]
    have zero : pluckerSix v w = 0 := by
      by_cases hw : w = 0
      · exact hw ▸ (pluckerSlice v).map_zero
      have ex : ∃ a : k, a • w = v := by
        by_contra! no
        exact ind (linearIndependent_fin2.mpr ⟨hw,no⟩)
      obtain ⟨a,rfl⟩ := ex
      rw [pluckerSix_smul_left,pluckerSix_self,smul_zero]
    rw [← D.value,zero]
    exact iff_of_true (by simpa using C.formHom.eval_smul 0 (0 : Vec k 6))
      (by simpa using D.formHom.eval_smul 0 (0 : Vec k 6))
  obtain ⟨c,ne,val⟩ := planeQuadric_tests_proportional _ D.nz _ D.hom _ C.formHom L ran irr agree
  refine ⟨c,ne,funext fun i ↦ ?_⟩
  let v : Vec k 4 := quadraticGridPoint (e i).1
  let w : Vec k 4 := quadraticGridPoint (e i).2
  change eval (pluckerSix v w) C.form = c * eval (pluckerSix v w) D.form
  rw [D.value,val]

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpChowGrid : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {r : ℕ} (e : Fin (r+1) ≃ ConicTestGrid),
    (∀ C : PlaneCurve k, C.grid e ≠ 0) ∧
    (∀ C D : PlaneCurve k, C.pts = D.pts ↔ ∃ c : k, c ≠ 0 ∧ C.grid e = c • D.grid e) ∧
    ∀ v w : Vec k 4, ∃ a : Vec k (r+1), ∀ C : PlaneCurve k,
      a ⬝ᵥ C.grid e = eval (pluckerSix v w) C.form

theorem Result.sharpChowGrid : Claim.sharpChowGrid := by
  intro k _ _ _ r e
  refine ⟨fun C ↦ C.gridNZ e,fun C D ↦ ⟨C.gridProportional D e,?_⟩,?_⟩
  · rintro ⟨c,nz,h⟩
    exact C.gridRecover D nz h
  intro v w
  obtain ⟨a,h⟩ := lineFunctional e v w
  exact ⟨a,fun C ↦ h _ C.formHom⟩

end DimensionGrowth
