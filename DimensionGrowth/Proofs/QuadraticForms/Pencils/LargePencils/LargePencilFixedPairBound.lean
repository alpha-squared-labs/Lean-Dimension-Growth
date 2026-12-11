/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre

/-! Uniform bound at fixed original endpoint scalars, including the pairs
deleted from the nonopposite transform. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Pencil

theorem regularPairTerm_norm_le {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {m : ℕ} (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) {F : Poly k (m+2)}
    (hom : F.IsHomogeneous 3) (P : Pencil k m) (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+
      dot (fun i ↦ eval t (P.b i)) x+eval t P.C) (h w : Vec k (m+2)) (a : Vec k 2) :
    ‖regularPairTerm ψ F P h w a‖ ≤ residueSize k^((m:ℝ)/2+2) := by
  classical
  unfold regularPairTerm
  split_ifs with live
  · exact regularCentre_fixedPair_norm_le ψ nt odd hom P model h w (a 0) (a 1) (mul_ne_zero_iff.mp live).2
  · rw [norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

end DimensionGrowth.Pencil
