/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeNonzeroRows
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! At zero full displacement the unrestricted opposite sum vanishes
off zero frequency; at the origin it is (q-1)q^8. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k]

theorem scalarPiece_opposite_at_zero (ψ : AddChar k ℂ) (nt : ψ≠1) (F : Poly k 10) (l : Vec k 10) :
    scalarPiece ψ F Set.univ (fun _ _ b r ↦ r≠0 ∧ b= -r) 0 l=
      if l=0 then ((Fintype.card k:ℂ)-1)*(Fintype.card k:ℂ)^8 else 0 := by
  classical
  let q : ℂ := Fintype.card k
  have nq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have term (b r : k) : phaseSum ψ {x | appendMask Set.univ (0:Vec k 10) x ∧ (r≠0 ∧ b= -r)}
      (fun x ↦ b*eval x F+r*eval (x+0) F+dot l x)=if r≠0 ∧ b= -r then
      (if l=0 then q^10 else 0) else 0 := by
    by_cases keep : r≠0 ∧ b= -r
    · obtain ⟨nr,rfl⟩ := keep
      simpa [phaseSum,appendMask,nr,q] using sum_char_dot ψ nt l
    simp [phaseSum,appendMask,keep]
  unfold scalarPiece
  rw [Finset.sum_comm]
  simp_rw [term]
  have each (r : k) : (∑ b : k,if r≠0 ∧ b= -r then (if l=0 then q^10 else 0) else 0)=
      if r=0 then 0 else (if l=0 then q^10 else 0) := by
    by_cases nr : r=0 <;> simp [nr]
  simp_rw [each]
  by_cases nl : l=0
  · simp only [ite_eq_left nl]
    have count : (∑ r : k,if r=0 then (0:ℂ) else q^10)=(q-1)*q^10 := by
      have split := Finset.sum_erase_add (s:=Finset.univ) (fun _ : k ↦ q^10) (Finset.mem_univ (0:k))
      have missing := Finset.sum_erase_add (s:=Finset.univ) (fun r : k ↦ if r=0 then (0:ℂ) else q^10) (Finset.mem_univ (0:k))
      simp only [ite_true,add_zero] at missing
      rw [←missing,Finset.sum_congr rfl (fun r hr ↦ ite_eq_right (Finset.ne_of_mem_erase hr))]
      change _+q^10=_ at split
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at split ⊢
      change _+q^10=q*q^10 at split
      linear_combination split
    rw [count]
    change q⁻¹^2*((q-1)*q^10)=(q-1)*q^8
    field_simp

  simp [nl]

end DimensionGrowth.SixPolarBinaryModel
