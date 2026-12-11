/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilReciprocalPhaseImage
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalPhaseJacobian

/-! The two toric coordinates and the other spatial variables in a single
polynomial ring, with the numerator on the actual Euclidean chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (m : ℕ)
local notation "B₀" => Poly R m
local notation "A₂" => Poly (B₀) 2
local notation "A₀" => Poly R (m+2)

def terminalIndex : Fin 2 ⊕ Fin m ≃ Fin (m+2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))

def terminalPlaneEquiv : A₂ ≃ₐ[R] A₀ :=
  (sumAlgEquiv R (Fin 2) (Fin m)).symm.trans (renameEquiv R (terminalIndex m))

@[simp] theorem terminalPlane_zero : terminalPlaneEquiv R m (X 0) = X 0 := by
  simp [terminalPlaneEquiv,terminalIndex,finSumFinEquiv_apply_left]; rfl

@[simp] theorem terminalPlane_one : terminalPlaneEquiv R m (X 1) = X (Fin.succ (0 : Fin (m+1))) := by
  simp [terminalPlaneEquiv,terminalIndex,finSumFinEquiv_apply_left]; rfl

@[simp] theorem terminalPlane_free (j : Fin m) : terminalPlaneEquiv R m (C (X j)) = X j.succ.succ := by
  simp [terminalPlaneEquiv,terminalIndex,finSumFinEquiv_apply_right]
  apply congrArg X
  apply Fin.ext
  simp

@[simp] theorem terminalPlane_const (r : R) : terminalPlaneEquiv R m (C (C r)) = C r := by
  simp [terminalPlaneEquiv]

theorem terminalPlane_monomial (a b : ℕ) : terminalPlaneEquiv R m ((X 0)^a*(X 1)^b) =
    terminalMonomial a b := by
  simp [terminalMonomial]

variable {R m}
theorem terminalPlane_numerator (v : A₂ →ₐ[B₀] A₂) (i : Fin (m+1)) (F : Poly R (m+1)) (d : ℕ) :
    terminalPlaneEquiv R m (v (reciprocalPhaseNumerator i F d)) =
      terminalNumerator i F d (terminalPlaneEquiv R m (v (X 0))) := by
  let e := terminalPlaneEquiv R m
  let w : Fin (m+2) → A₂ := Fin.cons (X 0) (i.insertNth 1 (fun j : Fin m ↦ C (X j)))
  have hom : (e.toRingHom.comp v.toRingHom).comp (eval₂Hom (C.comp C) w) =
      (aeval (R := R) (terminalSpatialVector i (e (v (X 0))))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change e (v (eval₂Hom (C.comp C) w (C r))) = _
      simp [e]
    · intro l
      change e (v (eval₂Hom (C.comp C) w (X l))) = _
      cases l using Fin.cases with
      | zero => simp [w,terminalSpatialVector]
      | succ l =>
        obtain rfl | ⟨j,rfl⟩ := Fin.eq_self_or_eq_succAbove i l <;>
          simp [w,e,terminalSpatialVector]
  exact DFunLike.congr_fun hom (familyNumerator F d)

end DimensionGrowth.WeilDeformation
