/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.PluckerContraction
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Height.MvPolynomial

/-! The rational intersection with a fixed plane has relative height
at most a fixed multiple of the Plücker height of the line. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

theorem pluckerSix_height_le (U : Submodule K (Vec K 4)) (b : Basis (Fin 2) K U) :
    Height.mulHeight (pluckerSix (b 0 : Vec K 4) (b 1 : Vec K 4)) ≤ planeHeight U := by
  let cols : Fin 6 → (Fin 2 → Fin 4) := ![![0,1],![0,2],![0,3],![1,2],![1,3],![2,3]]
  let full (c : Fin 2 → Fin 4) := (Matrix.of fun i j ↦ (b i : Vec K 4) (c j)).det
  have eq : pluckerSix (b 0 : Vec K 4) (b 1 : Vec K 4) = full ∘ cols := by
    funext j
    fin_cases j <;> simp [pluckerSix,full,cols,det_fin_two]
  rw [eq,planeHeight_eq_minors U b]
  exact Height.mulHeight_comp_le cols full

theorem fixedPlane_lineIntersection_height (P : Submodule K (Vec K 4)) (rank : finrank K P = 3) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ U : Submodule K (Vec K 4), finrank K U = 2 → ¬ U ≤ P →
      ∃ q ∈ linearPoints U, q ∈ linearPoints P ∧ q.mulHeight ≤ c*planeHeight U := by
  classical
  have proper : P ≠ ⊤ := by
    intro top
    rw [top,finrank_top,finrank_fin_fun] at rank
    contradiction
  obtain ⟨m,nm,sub⟩ := P.exists_le_ker_of_lt_top proper.lt_top
  have r := Module.Dual.finrank_ker_add_one_of_ne_zero nm
  rw [finrank_fin_fun] at r
  have ker := Submodule.eq_of_le_of_finrank_le sub (by omega)
  let y := (dotProductEquiv K (Fin 4)).symm m
  have value (x : Vec K 4) : dot y x = m x := congrArg (fun f : Module.Dual K (Vec K 4) ↦ f x)
    ((dotProductEquiv K (Fin 4)).apply_symm_apply m)
  let A (p : Fin 4 × Fin 6) := pluckerContraction y p.1 p.2
  let c : ℝ := (Nat.card (Fin 6) : ℝ) ^ Height.totalWeight K * Height.mulHeight A
  refine ⟨max 1 c,le_max_left ..,?_⟩
  intro U ur notIn
  let b := finBasisOfFinrankEq K U ur
  let v : Vec K 4 := b 0
  let w : Vec K 4 := b 1
  let z := m v • w - m w • v
  have inz : z ∈ U := U.sub_mem (U.smul_mem _ (b 1).property) (U.smul_mem _ (b 0).property)
  have plane : z ∈ P := by
    rw [ker]
    change m (m v • w - m w • v) = 0
    simp [mul_comm]
  have nz : z ≠ 0 := by
    intro h
    apply notIn
    have co := Fintype.linearIndependent_iff.mp b.linearIndependent ![-m w,m v] (by
      apply Subtype.ext
      simpa [Fin.sum_univ_two,sub_eq_add_neg,add_comm,z,v,w] using h)
    have mv : m v = 0 := co 1
    have mw : m w = 0 := neg_eq_zero.mp (co 0)
    intro x hx
    rw [ker]
    let t : U := ⟨x,hx⟩
    have s := congrArg (fun v : U ↦ m (v : Vec K 4)) (b.sum_equivFun t)
    change m (t : Vec K 4) = 0
    simpa only [Fin.sum_univ_two,Submodule.coe_add,Submodule.coe_smul_of_tower,
      map_add,map_smul,show m (b 0 : Vec K 4) = 0 from mv,
      show m (b 1 : Vec K 4) = 0 from mw,smul_zero,add_zero] using s.symm
  obtain ⟨a,eq⟩ := Projectivization.exists_smul_eq_mk_rep K z nz
  refine ⟨Projectivization.mk K z nz,?_,?_,?_⟩
  · change (Projectivization.mk K z nz).rep ∈ U
    rw [← eq]; exact U.smul_mem a inz
  · change (Projectivization.mk K z nz).rep ∈ P
    rw [← eq]; exact P.smul_mem a plane
  · have eval : (pluckerContraction y).mulVec (pluckerSix v w) = z := by
      rw [pluckerContraction_value,value,value]
    have ht := Height.mulHeight_linearMap_apply_le A (pluckerSix v w)
    change Height.mulHeight ((pluckerContraction y).mulVec (pluckerSix v w)) ≤ c*Height.mulHeight _ at ht
    rw [Projectivization.mulHeight_mk,← eval]
    exact ht.trans (mul_le_mul (le_max_right ..) (pluckerSix_height_le U b)
      (Height.mulHeight_pos _).le (le_trans zero_le_one (le_max_left ..)))

end DimensionGrowth
