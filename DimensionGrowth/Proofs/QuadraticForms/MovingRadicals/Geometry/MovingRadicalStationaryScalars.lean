/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalNonstationaryZero
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentre

/-! At zero centre and vanishing tangential gradient the punctured ratio
is bounded at every nonzero scale except possibly one, unless the frequency
is perpendicular to the displacement. -/
public noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil.ZeroCentre MovingEightZeroCentre
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}

/-- The free-scale sum is at most q² everywhere and at most 3q away from
the orthogonality equation. -/
theorem stationaryScaleSum (ψ : AddChar k ℂ) (nt : ψ≠1) (F : Poly k (N+2)) (h w : Vec k (N+2))
    (stat : front (m:=N) (n:=2) (gradientAt F h)=0) :
    let A := univ.filter (fun u : k ↦ u≠0)
    let total := ∑ u∈A, scaleTerm ψ F h w u
    (front (m:=N) (n:=2) w≠0 → total=0) ∧ ‖total‖≤residueSize k ^ 2 ∧
       (dot w h≠0 → ‖total‖≤3*residueSize k) := by
  intro A total
  let q := residueSize k
  let term := scaleTerm ψ F h w
  have qp : 0≤q := Nat.cast_nonneg _
  have count (S : Finset k) : (S.card:ℝ)≤q := by
    change (S.card:ℝ)≤(Fintype.card k:ℝ)
    exact_mod_cast S.card_le_univ
  by_cases v : front (m:=N) (n:=2) w=0
  swap
  · have zero : total=0 := sum_eq_zero fun u _ ↦ by simp [scaleTerm,stat,v]
    simp only [zero,norm_zero]
    exact ⟨fun _ ↦ trivial,sq_nonneg _,fun _ ↦ mul_nonneg (by norm_num) qp⟩
  let C := eval h F
  let D := dot w h
  have size (u : k) : ‖term u‖=‖punctured ψ (-(2*u*C+D)) 0 1‖ := by
    simp [term,scaleTerm,v,stat,C,D]
  have bound (u : k) : ‖term u‖≤q := (size u).trans_le (punctured_le ..)
  have small (u : k) (nu : 2*u*C+D≠0) : ‖term u‖≤2 := (size u).trans_le (punctured_nonzero ψ nt (neg_ne_zero.mpr nu) _ _)
  have many (S : Finset k) (m : ℝ) (pos : 0≤m) (one : ∀ u∈S,‖term u‖≤m) : ‖∑ u∈S,term u‖≤q*m :=
    (norm_sum_le ..).trans ((sum_le_sum one).trans (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (count S) pos))
  refine ⟨fun bad ↦ (bad v).elim,?_,?_⟩
  · rw [sq]; exact many A q qp fun u _ ↦ bound u
  intro active
  by_cases ex : ∃ u∈A,2*u*C+D=0
  swap
  · exact (many A 2 (by norm_num) (fun u hu ↦ small u (fun eq ↦ ex ⟨u,hu,eq⟩))).trans (by linarith)
  obtain ⟨u,hu,eq⟩ := ex
  have nonzero : C≠0 := fun no ↦ active (by simpa only [no,mul_zero,zero_add,D] using eq)
  have remain : ‖∑ a∈A.erase u,term a‖≤q*2 := many _ _ (by norm_num) (by
    intro a ha
    apply small
    intro flat
    have same : 2*a*C=2*u*C := add_right_cancel (flat.trans eq.symm)
    exact (mem_erase.mp ha).1 (mul_left_cancel₀ (NeZero.ne (2:k)) (mul_right_cancel₀ nonzero same)))
  change ‖∑ a∈A,term a‖≤3*q
  rw [←sum_erase_add _ _ hu]
  exact (norm_add_le ..).trans (by linarith [bound u])

end DimensionGrowth.MovingRadical
