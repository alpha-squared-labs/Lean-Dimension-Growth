/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.WeierstrassPoleFiltration
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic

/-! Rational points annihilating a nonzero function give distinct algebra
maps on its principal quotient. The degree of its norm is the dimension
of that quotient, also for a singular Weierstrass model. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical
namespace DimensionGrowth.WeierstrassPole

variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)

abbrev RationalPoint := {p : k × k // W.Equation p.1 p.2}

def pointEval (p : RationalPoint W) : W.CoordinateRing →ₐ[k] k :=
  Affine.CoordinateRing.evalAlgHom (W:=W) (x:=p.val.1) (y:=p.val.2) (by
    change (W.map (RingHom.id _)).Equation _ _
    simpa only [WeierstrassCurve.map_id] using p.property)

theorem pointEval_injective : Function.Injective (pointEval W) := by
  intro p q eq
  apply Subtype.ext
  apply Prod.ext
  · simpa only [pointEval,Affine.CoordinateRing.evalAlgHom_of_X] using
      DFunLike.congr_fun eq (AdjoinRoot.of W.polynomial (X : k[X]))
  · simpa only [pointEval,Affine.CoordinateRing.evalAlgHom_root] using
      DFunLike.congr_fun eq (AdjoinRoot.root W.polynomial)

/-- A nonzero function vanishing at all affine rational points has pole
order at least the number of those points. -/
theorem rationalPoint_card_le_order [Finite k] (f : W.CoordinateRing) (hf : f ≠ 0)
    (vanish : ∀ p : RationalPoint W, pointEval W p f = 0) :
    Nat.card (RationalPoint W) ≤ order W f := by
  let I : Ideal W.CoordinateRing := Ideal.span {f}
  let b := Affine.CoordinateRing.basis W
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hf
  let : Module.Finite k (W.CoordinateRing ⧸ I) :=
    Module.Finite.equiv (((I.quotientEquivPiSpan b hI).restrictScalars k).symm)
  let liftPoint (p : RationalPoint W) : (W.CoordinateRing ⧸ I) →ₐ[k] k :=
    Ideal.Quotient.liftₐ I (pointEval W p) (fun a ha ↦
      ((Ideal.span_singleton_le_iff_mem (RingHom.ker (pointEval W p))).2 (vanish p) ha :
        a ∈ RingHom.ker (pointEval W p)))
  have inj : Function.Injective liftPoint := by
    intro p q eq
    apply pointEval_injective W
    exact congrArg (fun φ : (W.CoordinateRing ⧸ I) →ₐ[k] k ↦ φ.comp (Ideal.Quotient.mkₐ k I)) eq
  exact (Nat.card_le_card_of_injective liftPoint inj).trans
    ((card_algHom_le_finrank k (W.CoordinateRing ⧸ I) k).trans_eq
      (finrank_quotient_span_eq_natDegree_norm b hf))

end DimensionGrowth.WeierstrassPole
