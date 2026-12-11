/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRuledFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil

/-! Scalar and endpoint coordinates on the independent ruling through
the displacement output. The rational term is seen in the first of
the actual coefficient outputs of the Fourier map. -/
public noncomputable section
open Matrix
namespace DimensionGrowth.PlaneConicFour

variable {K : Type} [Field K]

/-- Keeping the array factor `(p₀,p₂)` fixes the third coordinate of
the actual endpoint. The other active coordinate and the radical
coordinate remain independent of the first endpoint ratio. -/
theorem firstRulingParameters (t p : Vec K 4) (V : Vec K 2) (b r : K)
    (px : p 0≠0) (left : t 0≠0) (right : t 0+p 0≠0)
    (centre : b*t 0+r*(t 0+p 0)≠0) (independent : p 0*V 1-p 1*V 0≠0)
    (balance : b • ruledValues t+r • ruledValues (t+p)= -binarySegre ![p 0,p 2] V) :
    let ρ := t 0/p 0
    let u := t 1-ρ*p 1
    let μ := V 0/p 0
    let η := V 1-μ*p 1
    t 2=ρ*p 2 ∧ ρ≠0 ∧ ρ+1≠0 ∧ u≠0 ∧ η≠0 ∧
      b*ρ+r*(ρ+1)= -η/u ∧ r*(ρ+1)^2=(ρ+1)*(-μ+η*ρ/u) := by
  intro ρ u μ η
  have t0 : t 0=ρ*p 0 := (div_mul_cancel₀ _ px).symm
  have t1 : t 1=ρ*p 1+u := by dsimp [u];ring
  have mu : μ*p 0=V 0 := div_mul_cancel₀ _ px
  have eq₀ : b*(t 0*t 0)+r*((t 0+p 0)*(t 0+p 0))= -(p 0*V 0) := congrFun balance 0
  have eq₁ : b*(t 0*t 1)+r*((t 0+p 0)*(t 1+p 1))= -(p 0*V 1) := congrFun balance 1
  have eq₂ : b*(t 0*t 2)+r*((t 0+p 0)*(t 2+p 2))= -(p 2*V 0) := congrFun balance 2
  have alignment : (p 0*t 2-p 2*t 0)*(b*t 0+r*(t 0+p 0))=0 := by
    linear_combination p 0*eq₂-p 2*eq₀
  have t2 : t 2=ρ*p 2 := by
    have bare := sub_eq_zero.mp ((mul_eq_zero.mp alignment).resolve_right centre)
    apply mul_left_cancel₀ px
    rw [bare,t0]
    ring
  have nρ : ρ≠0 := fun zero ↦ left (by rw [t0,zero,zero_mul])
  have nρ₁ : ρ+1≠0 := fun zero ↦ right (by rw [t0,←add_one_mul,zero,zero_mul])
  have nη : η≠0 := by
    intro zero
    apply independent
    dsimp only [η] at zero
    linear_combination p 0*zero+p 1*mu
  have constant : b*ρ^2+r*(ρ+1)^2= -μ := by
    rw [t0] at eq₀
    apply mul_left_cancel₀ (pow_ne_zero 2 px)
    linear_combination eq₀+p 0*mu
  have mixed : u*(b*ρ+r*(ρ+1))= -η := by
    rw [t0,t1] at eq₁
    apply mul_left_cancel₀ px
    dsimp only [η]
    linear_combination eq₁-p 0*p 1*constant
  have nu : u≠0 := by
    intro zero
    rw [zero,zero_mul,zero_eq_neg] at mixed
    exact nη mixed
  have linear : b*ρ+r*(ρ+1)= -η/u :=
    (eq_div_iff nu).mpr (by rw [mul_comm];exact mixed)
  have last : r*(ρ+1)= -μ+η*ρ/u := by
    calc
      _=(b*ρ^2+r*(ρ+1)^2)-ρ*(b*ρ+r*(ρ+1)) := by ring
      _=_ := by rw [constant,linear]; ring
  refine ⟨t2,nρ,nρ₁,nu,nη,linear,?_⟩
  calc
    _=(ρ+1)*(r*(ρ+1)) := by ring
    _=_ := by rw [last]

end DimensionGrowth.PlaneConicFour
