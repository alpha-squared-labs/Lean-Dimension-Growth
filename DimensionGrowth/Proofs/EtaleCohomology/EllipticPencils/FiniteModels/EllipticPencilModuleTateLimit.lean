/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTorsionModuleReduction
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticFiniteTateDual

/-! The inverse limit after taking the geometric stalks of the actual
module sheaves. The coefficient action is integral, and every torsion
section of the geometric stalk lifts through the entire tower. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry WeierstrassCurve
open DimensionGrowth.EllipticArtinSchreier
open scoped Classical WeierstrassCurve DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.FixedSquareEllipticOpen

variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
  (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra (FixedSquareEllipticOpen.Ring m d e) Ω]
local notation "W" => equation m d e
local notation "G" => WeierstrassCurve.Affine.Point (WeierstrassCurve.toAffine (W⁄Ω))
local notation "Φ" => AffineEtaleStalk.modulePoint (Ring m d e) Ω

/-- The module of a stalk at precision n, with its integral action by reduction. -/
abbrev integralModuleStalk (n : ℕ) : ModuleCat.{0} ℤ_[2] :=
  (ModuleCat.restrictScalars.{0} (PadicInt.toZModPow n)).obj
    (((Φ).sheafFiber (A := ModuleCat.{0} (ZMod (2^n)))).obj (torsionModuleSheaf m d e n))

local notation "M" => integralModuleStalk m d e Ω

def integralStalkEquiv (n : ℕ) : M n ≃ₗ[ℤ_[2]] TwoLevel G n where
  __ := (torsionModuleStalk m d e n Ω).toAddEquiv
  map_smul' a x := (torsionModuleStalk m d e n Ω).map_smul (PadicInt.toZModPow n a) x

local notation "E" => integralStalkEquiv m d e Ω

/-- The underlying function is the stalk of the geometric doubling morphism. -/
def integralStalkReduction (n : ℕ) : M (n+1) →ₗ[ℤ_[2]] M n :=
  let f := (E n).symm.toLinearMap ∘ₗ doubleLinear G n ∘ₗ (E (n+1)).toLinearMap
  f.copy (fun x ↦ stalkReduction m d e n Ω x) (funext fun x ↦ (E n).eq_symm_apply.mpr
    (torsionModuleStalk_reduction m d e n Ω x))

local notation "D" => integralStalkReduction m d e Ω

def compatibleModuleStalks : Submodule ℤ_[2] (∀ n, M n) where
  carrier := {s | ∀ n, D n (s (n+1)) = s n}
  zero_mem' n := (D n).map_zero
  add_mem' {s t} hs ht n := ((D n).map_add _ _).trans (congrArg₂ (·+·) (hs n) (ht n))
  smul_mem' a s hs n := ((D n).map_smul a _).trans (congrArg (a • ·) (hs n))

local notation "T" => compatibleModuleStalks m d e Ω

/-- The geometric inverse limit of the original module stalks is the
integral Tate module by a coordinatewise linear equivalence. -/
def moduleTateStalk : T ≃ₗ[ℤ_[2]] twoAdicTate G where
  toFun s := ⟨fun n ↦ E n (s.val n), fun n ↦ (torsionModuleStalk_reduction m d e n Ω (s.val (n+1))).symm.trans
    (congrArg (E n) (s.property n))⟩
  invFun s := ⟨fun n ↦ (E n).symm (s.val n), fun n ↦ (E n).injective (by
    change E n (stalkReduction m d e n Ω ((E (n+1)).symm _)) = E n ((E n).symm _)
    have h := torsionModuleStalk_reduction m d e n Ω ((E (n+1)).symm (s.val (n+1)))
    exact h.trans ((congrArg (doubleAdd G n) ((E (n+1)).apply_symm_apply _)).trans
      ((s.property n).trans ((E n).apply_symm_apply _).symm)))⟩
  left_inv s := Subtype.ext (funext fun n ↦ (E n).symm_apply_apply _)
  right_inv s := Subtype.ext (funext fun n ↦ (E n).apply_symm_apply _)
  map_add' s t := Subtype.ext (funext fun n ↦ (E n).map_add _ _)
  map_smul' a s := Subtype.ext (funext fun n ↦ (E n).map_smul a _)

/-- Projection onto any finite layer of this actual stalk tower is onto. -/
theorem moduleStalk_projection_onto (n : ℕ) :
    Function.Surjective (fun s : T ↦ s.val n) := by
  intro x
  obtain ⟨y,hy⟩ := evaluateLevel_onto (geometricTorsionBases m d e Ω).some n (E n x)
  exact ⟨(moduleTateStalk m d e Ω).symm y, (E n).symm_apply_eq.mpr hy⟩

end DimensionGrowth.FixedSquareEllipticOpen
