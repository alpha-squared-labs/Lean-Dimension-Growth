/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularDirectionCentre
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightScaleEndpoints
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeQuadraticEvaluation
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import Mathlib.Tactic

/-! Complete the actual binary block at the free-scale ray. A symmetric
matrix giving preimages of the two linear twists suffices and lets both
ranks use the same cubic, linear and reciprocal coefficients. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingEightFreeRay
open MovingEightSingularDirection
open MovingEightZeroCentre (weights)
variable {k : Type} [Field k]

def pencilTwist (P : Pencil k 2) : Vec k 2 := fun i ↦ eval ![1,0] (P.b i)

def linearTwist (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) (u : k) : Vec k 2 :=
  fun i ↦ let j := (![6,7] : Fin 2 → Fin 8) i; l j+u*eval h (weights P b H j)

def parallel (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) (u : k) : k :=
  l 0+u*eval h (weights P b H 0)

/-- Coefficients of σs³, s, (σs)⁻¹ and -ρ in the completed ray phase. -/
def coefficients (J : Mat k 2) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (u : k) : Vec k 4 :=
  let B := pencilTwist P
  let C := linearTwist P b H h l u
  let ξ := l 5+u*eval h (pderiv 5 F)
  ![eval ![1,0] P.C - quad J B/4,
    (l 3+u*eval h (pderiv 3 F))-ξ*eval ![1,0] (b 0)-dot B (J *ᵥ C)/2,
    -ξ*parallel P b H h l u-quad J C/4,2*u*eval h F+dot l h]

theorem longitudinal_eq (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8)
    (u r s : k) (nz : u/(r*(1-r))*s ≠ 0) :
    longitudinal P b H h l u r s = -s*eval ![1,0] (b 0)-parallel P b H h l u/(u/(r*(1-r))*s) := by
  let σ := u/(r*(1-r))
  change -(parallel P b H h l u+σ*s^2*eval ![1,0] (b 0))/(σ*s) = -s*eval ![1,0] (b 0)-parallel P b H h l u/(σ*s)
  have nσ : σ ≠ 0 := left_ne_zero_of_mul nz
  have ns : s ≠ 0 := right_ne_zero_of_mul nz
  field_simp [nσ,ns]; ring

variable [Fintype k]

def gauss (ψ : AddChar k ℂ) (P : Pencil k 2) : ℂ := ∑ z : Vec k 2, ψ (quad P.M₀ z)

private theorem quadratic (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (A J : Mat k 2) (sym : A.IsSymm) (c : k) (nz : c ≠ 0) (t : Vec k 2) (lift : A *ᵥ (J *ᵥ t)=t) :
    (∑ z : Vec k 2, ψ (quad (c • A) z+dot t z)) =
      ψ (-quad J t/(4*c))*((quadraticChar k c:ℂ)^A.rank * ∑ z : Vec k 2,ψ (quad A z)) := by
  let w := J *ᵥ t
  let e := (2*c)⁻¹
  have dual : quad A w=quad J t := by change w ⬝ᵥ A *ᵥ (J *ᵥ t)=t ⬝ᵥ w; rw [lift,dotProduct_comm]
  have term (z : Vec k 2) : quad (c • A) z+dot t z= -quad J t/(4*c)+c*quad A (z+e • w) := by
    rw [Pencil.quad_smul_matrix,quad_translate A sym,dual,show A *ᵥ w=t from lift]
    dsimp only [e]
    rw [show (4:k)=2*2 by ring]
    field_simp [nz,Ring.two_ne_zero odd]; ring
  calc
    _ = ψ (-quad J t/(4*c))*∑ z, ψ (c*quad A (z+e • w)) := by simp only [term,AddChar.map_add_eq_mul,mul_sum]
    _ = ψ (-quad J t/(4*c))*∑ z, ψ (c*quad A z) := congrArg (ψ _*·)
      (Equiv.sum_comp (Equiv.addRight (e • w)) (fun z ↦ ψ (c*quad A z)))
    _ = _ := by rw [quadraticGauss_rankScaling ψ nt odd A sym c nz]

/-- Exact completion with the original frequency, solved longitudinal
coordinate and ratio character. No choice of a square root of a
determinant, or of a split quadratic basis, is needed. -/
theorem complete (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (J : Mat k 2) (sym : J.IsSymm) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (u r s : k) (nz : u/(r*(1-r))*s ≠ 0)
    (scalarLift : P.M₀ *ᵥ (J *ᵥ linearTwist P b H h l u) = linearTwist P b H h l u)
    (pencilLift : P.M₀ *ᵥ (J *ᵥ pencilTwist P) = pencilTwist P) :
    let σ := u/(r*(1-r))
    let c := coefficients J F P b H h l u
    ψ (scalarPhase F P h l u r s (longitudinal P b H h l u r s))*binaryTerm ψ P b H h l u r s =
      (ψ (u*eval h F)*gauss ψ P) * ((quadraticChar k (σ*s):ℂ)^P.M₀.rank *
        ψ (σ*c 0*s^3+c 1*s+c 2/(σ*s)-c 3*r)) := by
  intro σ c
  let B := pencilTwist P
  let C := linearTwist P b H h l u
  let μ := σ*s^2
  let t := μ • B+C
  have pre : P.M₀ *ᵥ (J *ᵥ t)=t := by
    simp only [t,mulVec_add,mulVec_smul,B,C,scalarLift,pencilLift]
  have lin (z : Vec k 2) : binaryPhase P b H h l u r s z = quad ((σ*s) • P.M₀) z+dot t z := by
    change _ + dot (C+μ • B) z = _ + dot (μ • B+C) z
    rw [add_comm C]
  have bin : binaryTerm ψ P b H h l u r s = ψ (-quad J t/(4*(σ*s)))*
      ((quadraticChar k (σ*s):ℂ)^P.M₀.rank*gauss ψ P) := by
    simpa [binaryTerm,phaseSum,lin,gauss] using quadratic ψ nt odd P.M₀ J P.sym₀ (σ*s) nz t pre
  let y := longitudinal P b H h l u r s
  have phase : scalarPhase F P h l u r s y+(-quad J t/(4*(σ*s))) =
      u*eval h F+(σ*c 0*s^3+c 1*s+c 2/(σ*s)-c 3*r) := by
    rw [show y= -s*eval ![1,0] (b 0)-parallel P b H h l u/(σ*s) from longitudinal_eq P b H h l u r s nz,
      show quad J t=μ^2*quad J B+2*μ*dot B (J *ᵥ C)+quad J C from Pencil.quad_expand J sym B C μ]
    rw [show c 0=eval ![1,0] P.C-quad J B/4 from rfl,
      show c 1=(l 3+u*eval h (pderiv 3 F))-(l 5+u*eval h (pderiv 5 F))*eval ![1,0] (b 0)-dot B (J *ᵥ C)/2 from rfl,
      show c 2= -(l 5+u*eval h (pderiv 5 F))*parallel P b H h l u-quad J C/4 from rfl,
      show c 3=2*u*eval h F+dot l h from rfl]
    dsimp only [scalarPhase]
    change σ*s^3*eval ![1,0] P.C + _+_+_-_+_ = _
    dsimp only [μ]
    rw [show (4:k)=2*2 by ring]
    have ns : σ ≠ 0 := left_ne_zero_of_mul nz
    have sx : s ≠ 0 := right_ne_zero_of_mul nz
    field_simp [ns,sx,Ring.two_ne_zero odd]
    ring
  rw [bin]
  have chars := congrArg ψ phase
  simp only [AddChar.map_add_eq_mul] at chars
  change ψ (scalarPhase F P h l u r s y)*(_*_) = _
  calc
    _ = (ψ (scalarPhase F P h l u r s y)*ψ (-quad J t/(4*(σ*s))))*
        ((quadraticChar k (σ*s):ℂ)^P.M₀.rank*gauss ψ P) := by ring
    _ = _ := by rw [chars]; ring

end DimensionGrowth.MovingEightFreeRay
