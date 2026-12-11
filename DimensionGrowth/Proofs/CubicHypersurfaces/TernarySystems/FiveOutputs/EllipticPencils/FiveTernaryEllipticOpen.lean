/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticDiscriminant
public import Mathlib.RingTheory.Localization.Away.Basic

/-! One integral Weierstrass equation on the discriminant open of the pencil.
Evaluation works over arbitrary coefficient extensions, including the
geometric generic point and every closed point. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
namespace DimensionGrowth.FixedSquareEllipticOpen

variable {k : Type} [Field k] (m d e : k)

abbrev Ring := Localization.Away (fixedSquareDiscriminant m d e)

def equation : WeierstrassCurve (Ring m d e) :=
  (fixedSquareDoubleCover (C m) (C d) (C e) X).curve.map (algebraMap k[X] (Ring m d e))

instance : (equation m d e).IsElliptic := by
  rw [isElliptic_iff, equation, map_Δ]
  exact IsLocalization.Away.algebraMap_isUnit (S := Ring m d e) (fixedSquareDiscriminant m d e)

variable {S : Type} [CommRing S] (φ : k →+* S) (t : S)

/-- A point of the parameter line factors through the discriminant open
precisely when its specialized Weierstrass discriminant is invertible. -/
theorem factors_iff :
    (∃ h : Ring m d e →+* S, h.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom φ t) ↔
      (fixedSquareDoubleCover (φ m) (φ d) (φ e) t).curve.IsElliptic := by
  let f := eval₂RingHom φ t
  have eq : (fixedSquareDoubleCover (C m) (C d) (C e) X).curve.map f =
      (fixedSquareDoubleCover (φ m) (φ d) (φ e) t).curve := by
    simp only [fixedSquareCurve_map, f, coe_eval₂RingHom, eval₂_C, eval₂_X]
  rw [← eq, isElliptic_iff, map_Δ]
  change (∃ h : Ring m d e →+* S, h.comp _ = f) ↔ IsUnit (f (fixedSquareDiscriminant m d e))
  constructor
  · rintro ⟨h, factor⟩
    rw [← factor]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Ring m d e) _).map h
  · intro unit
    exact ⟨IsLocalization.Away.lift _ unit, IsLocalization.Away.lift_comp _ unit⟩

/-- Every such factorization has the original equation as its exact fibre. -/
theorem fibre (h : Ring m d e →+* S)
    (over : h.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom φ t) :
    (equation m d e).map h = (fixedSquareDoubleCover (φ m) (φ d) (φ e) t).curve := by
  rw [equation, WeierstrassCurve.map_map, over, fixedSquareCurve_map]
  simp only [coe_eval₂RingHom, eval₂_C, eval₂_X]

end DimensionGrowth.FixedSquareEllipticOpen
