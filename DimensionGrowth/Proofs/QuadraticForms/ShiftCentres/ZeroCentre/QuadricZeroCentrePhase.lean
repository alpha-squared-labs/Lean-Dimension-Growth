/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFiniteSums
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreTwists
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityProjection

/-! The shifted cubic and its tangential linear phase at a zero centre. The symmetric matrix may
have a radical, so that the tangential coordinates include the inactive quadratic variables of the
quadric-span count in effective rank at least ten. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

def quadricZeroCentreRestriction (B : Fin N → Poly k 3) (i : Fin N) : Poly k 2 :=
  linearPullback flagTailLift (B i)

def quadricZeroCentreOutputs (B : Fin N → Poly k 3) (t : Vec k 3) : Vec k N :=
  fun i ↦ eval t (B i)

def quadricZeroCentreModel (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (x : Vec k N) (t : Vec k 3) : k :=
  t 0 * quad M x + dot (quadricZeroCentreOutputs B t) x + C t

def quadricZeroCentreShift (M : Mat k N) (B : Fin N → Poly k 3) (d : Vec k N) (p : Vec k 3) : Vec k N :=
  (2*p 0) • M.mulVec d + quadricZeroCentreOutputs B p

def quadricZeroCentrePairPhase (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (d v : Vec k N) (p l : Vec k 3) (U ρ : k) (z : Vec k 2) (x : Vec k N) : k :=
  let t := flagTailLift z - ρ • p
  (U/ρ)*quadricZeroCentreModel M B C x t +
    (U/(1-ρ))*quadricZeroCentreModel M B C (x+d) (t+p) + dot v x + dot l t

private theorem zeroCentre_quadratic_average [NeZero (2:k)]
    {B : Poly k 3} (hom : B.IsHomogeneous 2) (s p : Vec k 3) (U ρ : k) (n0 : ρ ≠ 0) (n1 : ρ ≠ 1) :
    (U/ρ)*eval (s-ρ • p) B + (U/(1-ρ))*eval (s-ρ • p+p) B =
      (U/(ρ*(1-ρ)))*eval s B+U*eval p B := by
  obtain ⟨P⟩ := quadraticPolar_exists hom
  have id : s-ρ • p+p=s+(1-ρ) • p := by rw [sub_smul,one_smul]; abel
  rw [id]
  have sym : P.form s p = P.form p s := P.symm.eq s p
  have eq : (U/ρ)*P.form (s-ρ • p) (s-ρ • p) + (U/(1-ρ))*P.form (s+(1-ρ) • p) (s+(1-ρ) • p) =
      (U/(ρ*(1-ρ)))*P.form s s + U*P.form p p := by
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,sym]
    field_simp [n0,sub_ne_zero.mpr n1.symm]
    ring
  simp only [P.diagonal] at eq
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination eq

/-- For b=U/rho and r=U/(1-rho), the quadratic terms in x cancel.
The new linear coefficient is the original frequency v plus U D and
sigma times the evaluated binary output. The phase at x=0 retains
the original cubic and the normal twist. -/
theorem quadricZeroCentre_pairPhase_linear [NeZero (2:k)] (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2) (C : Vec k 3 → k)
    (d v : Vec k N) (p l : Vec k 3) (U ρ : k) (n0 : ρ ≠ 0) (n1 : ρ ≠ 1)
    (z : Vec k 2) (x : Vec k N) :
    quadricZeroCentrePairPhase M B C d v p l U ρ z x =
      dot (v+U • quadricZeroCentreShift M B d p+(U/(ρ*(1-ρ))) •
        (fun i ↦ eval z (quadricZeroCentreRestriction B i))) x +
      quadricZeroCentrePairPhase M B C d v p l U ρ z 0 := by
  let s := flagTailLift z
  let t := s-ρ • p
  let A := quadricZeroCentreOutputs B
  let b := U/ρ
  let r := U/(1-ρ)
  let σ := U/(ρ*(1-ρ))
  have oldY : b*t 0 = -U*p 0 := by
    change (U/ρ)*(0-ρ*p 0) = _
    field_simp
    ring
  have newY : r*(t+p) 0 = U*p 0 := by
    change (U/(1-ρ))*(0-ρ*p 0+p 0)=_
    field_simp [sub_ne_zero.mpr n1.symm]
    ring
  have binary : (fun i ↦ eval z (quadricZeroCentreRestriction B i))=A s :=
    funext fun i ↦ eval_linearPullback flagTailLift z (B i)
  have freq : b • A t+r • A (t+p)=σ • A s+U • A p := funext fun i ↦
    zeroCentre_quadratic_average (hom i) s p U ρ n0 n1
  have linear : b*(A t ⬝ᵥ x)+r*(A (t+p) ⬝ᵥ x) = σ*(A s ⬝ᵥ x)+U*(A p ⬝ᵥ x) := by
    simpa only [add_dotProduct,smul_dotProduct,smul_eq_mul] using congrArg (fun w ↦ w ⬝ᵥ x) freq
  have translate : quad M (x+d)=quad M x+2*(M.mulVec d ⬝ᵥ x)+quad M d := by
    change (x+d) ⬝ᵥ M *ᵥ (x+d) = _
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
      sym.dotProduct_mulVec_comm (x := d) (y := x),dotProduct_comm (M.mulVec d) x]
    change _ = x ⬝ᵥ M *ᵥ x + 2*(x ⬝ᵥ M *ᵥ d) + d ⬝ᵥ M *ᵥ d
    ring
  rw [binary]
  change b*(t 0*quad M x+(A t ⬝ᵥ x)+C t) +
      r*((t+p) 0*quad M (x+d)+(A (t+p) ⬝ᵥ (x+d))+C (t+p)) + (v ⬝ᵥ x) + dot l t =
    (v+U • ((2*p 0) • M.mulVec d+A p)+σ • A s) ⬝ᵥ x +
      (b*(t 0*quad M 0+(A t ⬝ᵥ 0)+C t) +
       r*((t+p) 0*quad M (0+d)+(A (t+p) ⬝ᵥ (0+d))+C (t+p)) + (v ⬝ᵥ 0) + dot l t)
  rw [translate,zero_add]
  simp only [show quad M 0=0 from zero_dotProduct _,dotProduct_zero,dotProduct_add,add_dotProduct,
    smul_dotProduct,smul_eq_mul]
  linear_combination linear+(quad M x)*oldY+(quad M x+2*(M.mulVec d ⬝ᵥ x))*newY

end DimensionGrowth
