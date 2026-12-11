/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentrePhase

/-! Reindexing the three original normal coordinates on the hyperplane
of zero centres. The endpoint mask is pulled back on both translates. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

def quadricZeroCentreOriginalNormal (p : Vec k 3) (ρ : k) (z : Vec k 2) : Vec k 3 :=
  flagTailLift z - ρ • p

def quadricZeroCentreEndpointMask (O : Set (Vec k 3)) (p : Vec k 3) (ρ : k) (z : Vec k 2) : Prop :=
  quadricZeroCentreOriginalNormal p ρ z ∈ O ∧ quadricZeroCentreOriginalNormal p ρ z+p ∈ O

open scoped Classical in
/-- Every original retained normal coordinate on t_y+rho p_y=0
is uniquely t=(0,Z)-rho p. -/
theorem quadricZeroCentre_normalChange (O : Set (Vec k 3)) (p : Vec k 3) (ρ : k) (f : Vec k 3 → ℂ) :
    (∑ t ∈ Finset.univ.filter (fun t : Vec k 3 ↦ t ∈ O ∧ t+p ∈ O ∧ (t+ρ • p) 0=0), f t) =
      ∑ z ∈ Finset.univ.filter (quadricZeroCentreEndpointMask O p ρ), f (quadricZeroCentreOriginalNormal p ρ z) := by
  classical
  let J := quadricZeroCentreOriginalNormal p ρ
  have restore (z : Vec k 2) : J z+ρ • p = flagTailLift z := sub_add_cancel .. 
  have coords (z : Vec k 2) : Fin.tail (J z+ρ • p)=z := by
    rw [restore]; funext i; simp [Fin.tail,flagTailLift]
  symm
  refine Finset.sum_bij (fun z _ ↦ J z) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro z hz
    obtain ⟨o,o'⟩ := (Finset.mem_filter.mp hz).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,o,o',by rw [restore]; simp [flagTailLift]⟩
  · intro z _ w _ same
    exact (coords z).symm.trans ((congrArg (fun t ↦ Fin.tail (t+ρ • p)) same).trans (coords w))
  · intro t ht
    obtain ⟨o,o',head⟩ := (Finset.mem_filter.mp ht).2
    let z := Fin.tail (t+ρ • p)
    have recover : J z=t := by
      apply add_right_cancel (b := ρ • p)
      rw [restore]
      funext i
      cases i using Fin.cases with
      | zero => simpa [flagTailLift] using head.symm
      | succ j => simp [flagTailLift,z,Fin.tail]
    exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,show J z∈O ∧ J z+p∈O by rw [recover]; exact ⟨o,o'⟩⟩,recover⟩

open scoped Classical in
theorem quadricZeroCentre_original_phaseSlice (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (C₀ : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C₀ x t)
    (O : Set (Vec k 3)) (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (U ρ : k) :
    phaseSum ψ {a : Vec k (N+3) | back a ∈ O ∧ back a+p ∈ O ∧ (back a+ρ • p) 0=0}
      (fun a ↦ (U/ρ)*eval a F+(U/(1-ρ))*eval (a+Fin.append d p) F+dot (Fin.append v l) a) =
      ∑ z ∈ Finset.univ.filter (quadricZeroCentreEndpointMask O p ρ),
        ∑ x : Vec k N, ψ (quadricZeroCentrePairPhase M B C₀ d v p l U ρ z x) := by
  classical
  let keep (t : Vec k 3) := t∈O ∧ t+p∈O ∧ (t+ρ • p) 0=0
  let g (x : Vec k N) (t : Vec k 3) := ψ ((U/ρ)*quadricZeroCentreModel M B C₀ x t+
    (U/(1-ρ))*quadricZeroCentreModel M B C₀ (x+d) (t+p)+dot v x+dot l t)
  have val (x : Vec k N) (t : Vec k 3) :
      ψ ((U/ρ)*eval (Fin.append x t) F+(U/(1-ρ))*eval (Fin.append x t+Fin.append d p) F+
        dot (Fin.append v l) (Fin.append x t))=g x t := by
    have sum : Fin.append x t+Fin.append d p=Fin.append (x+d) (t+p) := by
      funext i; cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
    have pair : dot (Fin.append v l) (Fin.append x t)=dot v x+dot l t := by
      simp [dot,Fin.sum_univ_add,-Fin.natAdd_eq_addNat]
    rw [sum,model,model,pair]; dsimp [g]; congr 1; ring
  unfold phaseSum
  rw [←(Fin.appendEquiv (α := k) N 3).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ = ∑ t : Vec k 3, ∑ x : Vec k N, if keep t then g x t else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro x _
      have tail : back (Fin.append x t)=t := funext fun i ↦ Fin.append_right ..
      rw [show (Fin.appendEquiv (α := k) N 3) (x,t)=Fin.append x t from rfl]
      simp only [Set.mem_ofPred_eq,tail,val x t,keep]
    _ = ∑ t ∈ Finset.univ.filter keep, ∑ x : Vec k N, g x t := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      change (∑ x : Vec k N, if keep t then g x t else 0) = if keep t then ∑ x : Vec k N, g x t else 0
      by_cases h : keep t <;> simp only [h,ite_true,ite_false,Finset.sum_const_zero]
    _ = _ := quadricZeroCentre_normalChange O p ρ (fun t ↦ ∑ x : Vec k N, g x t)

end DimensionGrowth
