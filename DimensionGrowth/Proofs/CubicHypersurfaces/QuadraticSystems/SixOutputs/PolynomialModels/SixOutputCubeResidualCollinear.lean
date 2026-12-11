/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubeResidualWeil
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisMoving
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisStationary

/-! On collinear endpoint moments the cube of the last coordinate becomes
an exact shift of two coefficients of the pure phase. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth.SixOutputCube
open SixOutputPureAxis
variable {k : Type} [Field k] [Fintype k]

def correctedC (g P W c : k) := c+g*P*(W/P)^3
def correctedL (g P W V l : k) := l-g*V*(W/P)^3

private theorem collinear_sum (ψ : AddChar k ℂ) (g P W V U c d l e : k) (hp : P≠0) (zero : gap P W V U=0) :
    sumOver ψ P W V U (exponent g P W c d l e)=
      scalarSum ψ P W V U (correctedC g P W c) d (correctedL g P W V l) e := by
  unfold sumOver scalarSum
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun w _ ↦ ?_
  split_ifs with h
  swap
  · rfl
  apply congrArg ψ
  obtain ⟨_,_,_,ht,e₀,e₁⟩ := h
  have lin : (b*x+r*(x+P))*(P*w-W*x)=0 := by
    dsimp [gap] at zero
    linear_combination P*e₁-W*e₀-zero
  have eqw : w=(W/P)*x := by
    have eq := (mul_eq_zero.mp lin).resolve_left ht
    field_simp [hp];linear_combination eq
  let a := W/P
  have aw : a*P=W := div_mul_cancel₀ _ hp
  change w=a*x at eqw
  have eqplus : w+W=a*(x+P) := by linear_combination eqw-aw
  dsimp only [exponent,phase,correctedC,correctedL]
  change _=r*(x+P)*((c+g*P*a^3)*(x+P)+d*(w+W))+(l-g*V*a^3)*x+e*w
  rw [eqplus,eqw]
  linear_combination g*a^3*x*e₀

private theorem stationary_sum_of_no_shift (ψ : AddChar k ℂ) (g V U c d l e : k) :
    sumOver ψ 0 0 V U (exponent g 0 0 c d l e)=
      scalarSum ψ 0 0 V U c d (l-g*V*(U/V)^3) e := by
  unfold sumOver scalarSum
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun w _ ↦ ?_
  split_ifs with h
  swap
  · rfl
  have p := (stationary_allowed 0 V U b r x w).mp h
  have ew : w=(U/V)*x := by simpa [endpoint,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using p.2.2.2.2
  have eq := h.2.2.2.2.1
  simp only [add_zero] at eq
  apply congrArg ψ
  rw [ew]
  dsimp [exponent,phase]
  linear_combination g*(U/V)^3*x*eq

private theorem stationary_empty (ψ : AddChar k ℂ) (g W U c d l e : k) :
    sumOver ψ 0 W 0 U (exponent g 0 W c d l e)=0 := by
  unfold sumOver
  have no (b r x w : k) : ¬allowed 0 W 0 U b r x w := fun h ↦ ((stationary_allowed W 0 U b r x w).mp h).2.1 rfl
  simp [no]

theorem cube_trivial (ψ : AddChar k ℂ) (g P W V U c d l e : k) :
    ‖sumOver ψ P W V U (exponent g P W c d l e)‖≤residueSize k^2 := by
  by_cases nz : gap P W V U=0
  · by_cases hp : P=0
    · subst P
      rcases mul_eq_zero.mp (show V*W=0 from by simpa [gap] using nz) with nv | nw
      · subst V;rw [stationary_empty,norm_zero];exact sq_nonneg _
      · subst W;rw [stationary_sum_of_no_shift];exact stationary_trivial ..
    · rw [collinear_sum ψ g P W V U c d l e hp nz,moving_sum ψ _ _ _ _ _ _ _ _ hp]
      exact ((norm_sum_le ..).trans (sum_le_sum fun t _ ↦ masked_line_bound ψ _ _)).trans_eq (by simp [residueSize];ring)
  · rw [slope_sum ψ P W V U nz]
    exact ((norm_sum_le ..).trans (sum_le_sum fun t _ ↦ masked_line_bound ψ _ _)).trans_eq (by simp [residueSize];ring)

theorem collinear_nonconstant (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (g P W V U c d l e : k) (hp : P≠0) (zero : gap P W V U=0)
    (active : quadraticFactor P W (correctedC g P W c) d≠0) :
    ‖sumOver ψ P W V U (exponent g P W c d l e)‖≤residueSize k*(Real.sqrt (residueSize k)+5) := by
  rw [collinear_sum ψ g P W V U c d l e hp zero]
  exact moving_bound ψ nt odd _ _ _ _ _ _ _ _ hp (Or.inl active)

end DimensionGrowth.SixOutputCube
