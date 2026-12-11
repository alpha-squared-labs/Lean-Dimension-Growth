/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPolynomialFiniteTop
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RepresentationLAdicSheafLevels
import Mathlib.Analysis.Normed.Ring.Finite

/-! Integral and residual characters of the actual rational rank-one
representation. Its chosen stable lattice has the same scalar action at
every precision since conjugation fixes scalars. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
open Stacks.GroupCohomology Matrix
namespace DimensionGrowth.PhasePair
open ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] (ψ : AddChar k ℚ_[ℓ])

/-- The integral lift with precisely the given values in the rational field. -/
def phaseIntegralCharacter : AddChar k ℤ_[ℓ] where
  toFun a := ⟨ψ a, (ψ.norm_apply a).le⟩
  map_zero_eq_one' := Subtype.ext ψ.map_zero_eq_one
  map_add_eq_mul' a b := Subtype.ext (ψ.map_add_eq_mul a b)

abbrev phaseResidueCharacter (n : ℕ) : AddChar k (ZMod (ℓ^(n+1))) :=
  (PadicInt.toZModPow (n+1)).toMonoidHom.compAddChar (phaseIntegralCharacter ℓ ψ)

/-- Nontriviality survives reduction at every precision. -/
theorem phaseResidueCharacter_ne_one (n : ℕ) (nt : ψ ≠ 1) (aux : ℓ ≠ ringChar k) :
    phaseResidueCharacter ℓ ψ n ≠ 1 := by
  have integral : ∑ a, phaseIntegralCharacter ℓ ψ a = 0 := by
    apply PadicInt.coe_inj.mp
    change PadicInt.Coe.ringHom (∑ a, phaseIntegralCharacter ℓ ψ a) = _
    rw [map_sum]
    exact AddChar.sum_eq_zero_of_ne_one nt
  let red := PadicInt.toZModPow (p := ℓ) (n+1)
  have residual : ∑ a, phaseResidueCharacter ℓ ψ n a = 0 := by
    change ∑ a, red (phaseIntegralCharacter ℓ ψ a) = _
    rw [← map_sum, integral, map_zero]
  intro eq
  rw [eq] at residual
  have hc : (Fintype.card k : ZMod ℓ) = 0 := by
    simpa using congrArg (phaseLevelReduction ℓ n) residual
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨a,_,card⟩ := FiniteField.card k p
  rw [card, Nat.cast_pow] at hc
  exact aux ((Nat.prime_dvd_prime_iff_eq Fact.out (Fact.out : p.Prime)).mp
    ((ZMod.natCast_eq_zero_iff p ℓ).mp (eq_zero_of_pow_eq_zero hc)))

variable {A : Type} [CommRing A] [Algebra k A] [ConnectedSpace (Spec (.of A))]
  (P : A) (x : GeometricPoint (Spec (.of A)))
local notation "ρ" => phaseRepresentation P ψ x
local notation "cont" => (phaseRepresentation_input P ψ x (fun _ : Unit ↦ 1) (ringChar k)).1
local notation "intρ" => integralModel (ρ) (cont)
local notation "v" => fibreLift (k := k) P x

/-- Conjugating to the integral model leaves the scalar matrix unchanged,
including for the lattice selected by the representation-sheaf construction. -/
theorem phaseIntegralModel_scalar (γ : EtaleFundamentalGroup (Spec (.of A)) x) :
    (intρ γ).val = Matrix.scalar (Fin 1) (artinSchreierCharacter k A P (phaseIntegralCharacter ℓ ψ) x (v) γ : ℤ_[ℓ]) := by
  let χ := character P ψ x (v) γ
  let T := (exists_conj_integral (ρ) (cont)).choose
  have conj : T⁻¹ * (ρ γ) * T = (ρ γ) := by
    change T⁻¹ * (GeneralLinearGroup.scalar (Fin 1) χ) * T = _
    rw [← GeneralLinearGroup.scalar_commute, mul_assoc, inv_mul_cancel, mul_one]
    rfl
  have eq := (map_integralModel (ρ) (cont) γ).trans conj
  ext a b : 1
  fin_cases a
  fin_cases b
  apply PadicInt.coe_inj.mp
  have h := congrArg (fun M : GL (Fin 1) ℚ_[ℓ] ↦ M.val 0 0) eq
  change ((intρ γ).val 0 0 : ℚ_[ℓ]) = (Matrix.scalar (Fin 1) (χ : ℚ_[ℓ])) 0 0 at h
  rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h ⊢
  exact h

/-- Level by level the lattice of the phase representation is the
rank-one continuous module used to define the finite Artin–Schreier sheaf. -/
def phaseRepresentationLevelIso (n : ℕ) :
    levelModule.{1,1} (intρ) (continuous_integralModel (ρ) (cont)) (n+1) ≅
      characterContinuousModule (ZMod (ℓ^(n+1)))
        (artinSchreierCharacter k A P (phaseResidueCharacter ℓ ψ n) x (v))
        (isOpen_ker_artinSchreierCharacter k A P _ _ x (v)) := by
  let R := ZMod (ℓ^(n+1))
  let e : ULift.{1} (Fin 1 → R) ≃ₗ[R] ULift.{1} R :=
    (ULift.moduleEquiv.trans (LinearEquiv.funUnique (Fin 1) R R)).trans ULift.moduleEquiv.symm
  refine finiteTypeContinuousModuleIsoOfLinearEquiv R e fun γ u ↦ ?_
  apply ULift.ext
  change (levelRepresentation (intρ) (n+1) γ u.down) 0 = _ * u.down 0
  rw [levelRepresentation_apply, phaseIntegralModel_scalar]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Matrix.map_apply,
    Matrix.scalar_apply, Subsingleton.elim (default : Fin 1) 0, Matrix.diagonal_apply_eq]
  rfl

end DimensionGrowth.PhasePair
