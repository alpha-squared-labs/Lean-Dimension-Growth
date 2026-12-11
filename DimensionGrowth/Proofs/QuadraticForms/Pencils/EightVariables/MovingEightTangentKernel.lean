/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Models
import Mathlib.Tactic

/-! The constant and degree-one kernels of the tangential moving pencil.
The six tangent coordinates are (a₁,a₂,a₀,ξ,x₁,x₂). -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k] [NeZero (2:k)]

/-- The symmetric matrix of the quadratic member on the canonical six-space. -/
def tangentMatrix (t : Vec k 2) (M : Mat k 2) : Mat k 6 :=
  !![0,0,0,t 0/2,0,0; 0,0,0,t 1/2,0,0; 0,0,0,0,0,0;
     t 0/2,t 1/2,0,0,0,0; 0,0,0,0,M 0 0,M 0 1; 0,0,0,0,M 1 0,M 1 1]

private def lastTwo (z : Vec k 6) : Vec k 2 := ![z 4,z 5]

private theorem tangent_kernel_iff (t : Vec k 2) (M : Mat k 2) (z : Vec k 6) :
    tangentMatrix t M *ᵥ z=0 ↔ t 0*z 3=0 ∧ t 1*z 3=0 ∧ t 0*z 0+t 1*z 1=0 ∧ M *ᵥ lastTwo z=0 := by
  have row (i : Fin 6) : (tangentMatrix t M *ᵥ z) i =
      (![t 0*z 3/2,t 1*z 3/2,0,(t 0*z 0+t 1*z 1)/2,(M *ᵥ lastTwo z) 0,(M *ᵥ lastTwo z) 1] : Vec k 6) i := by
    fin_cases i <;> simp [lastTwo,tangentMatrix,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
  constructor
  · intro h
    have zero (i : Fin 6) := (row i).symm.trans (congrFun h i)
    refine ⟨?_,?_,?_,?_⟩
    · simpa [NeZero.ne (2:k)] using zero 0
    · simpa [NeZero.ne (2:k)] using zero 1
    · simpa [NeZero.ne (2:k)] using zero 3
    · funext i; fin_cases i
      · exact zero 4
      · exact zero 5
  · rintro ⟨a,b,c,d⟩
    funext i
    rw [row]
    fin_cases i <;> simp [a,b,c,d]

omit [NeZero (2:k)] in
private theorem binary_expand (t : Vec k 2) : t=t 0 • (![1,0] : Vec k 2)+t 1 • (![0,1] : Vec k 2) := by
  funext i; fin_cases i <;> simp

/-- The fixed radical in the standard frame consists exactly of the a₀
axis. The regular member of the binary residual pencil may be arbitrary. -/
theorem commonKernel_iff (P : Pencil k 2) (reg : P.regular) (z : Vec k 6) :
    (∀ t : Vec k 2,tangentMatrix t (P.matrix t) *ᵥ z=0) ↔
      ∃ a : k,z=![0,0,a,0,0,0] := by
  constructor
  · intro all
    obtain ⟨p,unit⟩ := reg
    have first := (tangent_kernel_iff _ _ _).mp (all ![1,0])
    have second := (tangent_kernel_iff _ _ _).mp (all ![0,1])
    have last := Matrix.mulVec_injective_of_det_ne_zero unit
      (((tangent_kernel_iff _ _ _).mp (all p)).2.2.2.trans (mulVec_zero _).symm)
    have a : z 0=0 := by simpa using first.2.2.1
    have b : z 1=0 := by simpa using second.2.2.1
    have c : z 3=0 := by simpa using first.1
    refine ⟨z 2,?_⟩
    funext i; fin_cases i <;> first | exact a | exact b | rfl | exact c | exact congrFun last 0 | exact congrFun last 1
  · rintro ⟨a,rfl⟩ t
    exact (tangent_kernel_iff ..).mpr (by simp [lastTwo,show (![0,0]:Vec k 2)=0 by funext i; fin_cases i <;> rfl])

/-- The coefficient vectors of every linear kernel section are accounted
for by one scalar moving generator and an arbitrary common-radical term.
Polarizing at a regular residual member eliminates the two x coordinates. -/
theorem linearKernel_iff (P : Pencil k 2) (reg : P.regular) (v : Vec k 2 →ₗ[k] Vec k 6) :
    (∀ t,tangentMatrix t (P.matrix t) *ᵥ v t=0) ↔
      ∃ (c : k) (ℓ : Vec k 2 →ₗ[k] k), ∀ t,v t=![-c*t 1,c*t 0,ℓ t,0,0,0] := by
  constructor
  · intro all
    have ker (t) := (tangent_kernel_iff _ _ _).mp (all t)
    let X := (LinearMap.funLeft k k (![4,5] : Fin 2 → Fin 6)).comp v
    have last (t) : P.matrix t *ᵥ X t=0 := by
      have eq : X t=lastTwo (v t) := by funext i; fin_cases i <;> rfl
      exact eq ▸ (ker t).2.2.2
    obtain ⟨p,unit⟩ := reg
    have xp := Matrix.mulVec_injective_of_det_ne_zero unit ((last p).trans (mulVec_zero _).symm)
    have every (t) : X t=0 := by
      have eq := last (p+t)
      have add : P.matrix (p+t)=P.matrix p+P.matrix t := by simp only [Pencil.matrix,Pi.add_apply,add_smul]; abel
      rw [add,map_add,xp,zero_add,add_mulVec,last,add_zero] at eq
      exact Matrix.mulVec_injective_of_det_ne_zero unit (eq.trans (mulVec_zero _).symm)
    let e := (![1,0] : Vec k 2)
    let f := (![0,1] : Vec k 2)
    have u₀ : v e 0=0 := by simpa [e] using (ker e).2.2.1
    have u₃ : v e 3=0 := by simpa [e] using (ker e).1
    have w₁ : v f 1=0 := by simpa [f] using (ker f).2.2.1
    have w₃ : v f 3=0 := by simpa [f] using (ker f).2.1
    have cross := (ker (e+f)).2.2.1
    rw [map_add] at cross
    simp only [Pi.add_apply,u₀,w₁,zero_add,add_zero] at cross
    change (1+0)*v f 0 + (0+1)*v e 1=0 at cross
    have w₀ : v f 0 = -v e 1 := by linear_combination cross
    refine ⟨v e 1,(LinearMap.proj (R:=k) (φ:=fun _ : Fin 6 ↦ k) 2).comp v,?_⟩
    intro t
    have expr : v t=t 0 • v e+t 1 • v f :=
      (congrArg v (binary_expand t)).trans (by rw [map_add,map_smul,map_smul])
    funext i; fin_cases i
    · simp [congrFun expr 0,u₀,w₀,mul_comm]
    · simp [congrFun expr 1,w₁,mul_comm]
    · rfl
    · simp [congrFun expr 3,u₃,w₃]
    · exact congrFun (every t) 0
    · exact congrFun (every t) 1
  · rintro ⟨c,ℓ,values⟩ t
    rw [values]
    apply (tangent_kernel_iff ..).mpr
    simp [lastTwo,show (![0,0]:Vec k 2)=0 by funext i; fin_cases i <;> rfl]
    ring

end DimensionGrowth.MovingEightPair
