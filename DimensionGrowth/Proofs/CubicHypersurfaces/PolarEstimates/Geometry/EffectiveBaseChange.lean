/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Invariance of the rank of the first polar map under extension of
the coefficient field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem effective_baseChange {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (F : Poly k n) : effective (MvPolynomial.map (algebraMap k E) F) = effective F := by
  let s := Set.range fun i ↦ pderiv i F
  let V := Submodule.span k s
  let e := (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k E).toLinearEquiv
  have spanEq : (V.baseChange E).map e.toLinearMap =
      Submodule.span E (Set.range fun i ↦ pderiv i (MvPolynomial.map (algebraMap k E) F)) := by
    rw [show V = Submodule.span k s from rfl, Submodule.baseChange_span, Submodule.map_span,
      Set.image_image, show s = Set.range (fun i ↦ pderiv i F) from rfl, ← Set.range_comp']
    congr 2
    funext i
    simp [e, pderiv_map]
  calc
    _ = finrank E ((V.baseChange E).map e.toLinearMap) :=
      congrArg (fun W : Submodule E (Poly E n) ↦ finrank E W) spanEq.symm
    _ = finrank E (V.baseChange E) := e.finrank_map_eq _
    _ = _ := (Submodule.toBaseChange.toLinearEquiv E V).symm.finrank_eq.trans (Module.finrank_baseChange ..)

end DimensionGrowth
