/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilCrossWeights
import Mathlib.LinearAlgebra.Dual.Basis

/-! Evaluate the intrinsic cross tensor in arbitrary bases of the
three geometric quotient spaces. The independence and spanning needed
by the weighted minor bounds follow from constant cross rank. -/

public noncomputable section
open Matrix Module Submodule
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {n e f : ℕ}

theorem binaryNormalBasis_det (t : Fin 2 → Vec k 2) (independent : LinearIndependent k t) :
    t 0 0*t 1 1-t 0 1*t 1 0≠0 := by
  let N : Mat k 2 := Matrix.of t
  have rows : LinearIndependent k N.row := independent
  exact ((Matrix.det_fin_two N).symm.trans_ne
    (((Matrix.isUnit_iff_isUnit_det N).mp (Matrix.linearIndependent_row_iff_isUnit.mp rows)).ne_zero))

/-- On normal and cross bases, and a basis of the radical span, all
cross rows for a single normal and all cross rows for a single cross
column are independent. Together the rows span the full radical dual. -/
theorem crossCoordinateRows (P : Pencil k n) (W A : Submodule k (Vec k n))
    (image : ∀ t : Vec k 2,t≠0 → W.map (P.matrix t).mulVecLin=A) (rad : P.commonRadical=⊥)
    (t : Fin 2 → Vec k 2) (nt : LinearIndependent k t)
    (z : Fin e → Vec k n) (nz : LinearIndependent k z)
    (direct : Disjoint (span k (Set.range z)) (coordinateAnnihilator A))
    (gen : coordinateAnnihilator A ⊔ span k (Set.range z)=⊤)
    (b : Basis (Fin f) k W) :
    let H (i : Fin 2) (j : Fin e) (l : Fin f) := z j ⬝ᵥ (P.matrix (t i)) *ᵥ (b l : Vec k n)
    (∀ i,LinearIndependent k (H i)) ∧ (∀ j,LinearIndependent k (fun i ↦ H i j)) ∧
      span k (Set.range (fun ij : Fin 2 × Fin e ↦ H ij.1 ij.2))=⊤ := by
  intro H
  let L := b.dualBasis.equivFun
  have values (i j) : L (P.crossAtNormal W (t i) (z j))=H i j :=
    funext fun l ↦ b.dualBasis_equivFun _ _
  have out (j) : z j∉coordinateAnnihilator A := fun dead ↦ nz.ne_zero j
    (Submodule.disjoint_def.mp direct _ (subset_span (Set.mem_range_self j)) dead)
  constructor
  · intro i
    have kernel := P.crossAtNormal_kernel W A (t i) (image _ (nt.ne_zero i))
    have rows := nz.map (f:=P.crossAtNormal W (t i)) (kernel.symm ▸ direct)
    exact (funext (values i)) ▸ rows.map' L.toLinearMap L.ker
  constructor
  · intro j
    have columns := nt.map' (P.crossAtColumn W (z j)) (LinearMap.ker_eq_bot.mpr
      (P.crossAtColumn_injective W A image (z j) (out j)))
    exact (funext (fun i ↦ values i j)) ▸ columns.map' L.toLinearMap L.ker
  · let T (ij : Fin 2 × Fin e) := P.crossAtNormal W (t ij.1) (z ij.2)
    have full : span k (Set.range T)=⊤ := P.crossFunctionals_span W A image rad t (binaryNormalBasis_det t nt) z gen
    have id : (fun ij : Fin 2 × Fin e ↦ H ij.1 ij.2)=L ∘ T := funext fun ij ↦ (values ij.1 ij.2).symm
    rw [id,Set.range_comp]
    change span k (L.toLinearMap '' Set.range T)=⊤
    rw [←Submodule.map_span,full,Submodule.map_top,L.range]

end DimensionGrowth.Pencil
