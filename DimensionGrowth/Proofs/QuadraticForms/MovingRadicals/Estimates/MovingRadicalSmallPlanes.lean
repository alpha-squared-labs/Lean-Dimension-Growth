/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalZeroOutputRows
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPreparedPrincipal

/-! On the generically vanishing-output alternative the effective
Gaussian, the actual scalar projection and the displacement support
leave only explicitly listed low-dimensional strata. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical MovingEightPair

@[expose] def smallPlaneRows {k : Type} [Field k] [Fintype k] {N r : ℕ} (C b : ℕ)
    (P : Pencil k N) (F : Poly k (N+2)) (M : EndpointOpen k) (ψ : AddChar k ℂ) : Prop :=
  let row (T : Vec k ((N+2)+(N+2)) → Vec k 2 → ℂ) := fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (T z)) C b
  ((r=5 ∨ r=6) → row (offCurveTerm P F ψ M.test M)) ∧
    (N=7 → r=5 → row (singleCurveTerm P F ψ M.test M)) ∧
    ((N=7 ∧ r=5 ∨ N≤9 ∧ r=6 ∨ N=8 ∧ r=7) → row (freeCurveTerm P F ψ M.test M))

private theorem remainingZeroPieces (N r C₀ b₀ : ℕ) (wide : 7≤N) (five : 5≤r) (proper : r<N)
    (budget : N+8≤3*r) :
    ∃ (C b : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k → ringChar k≠2 →
    ∀ (P : Pencil k N) (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 → finrank k P.commonRadical=0 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    (∀ t : Vec (Alg k) 2,(geometricMember P t).rank≤r) →
    ∀ (I : Fin r ↪ Fin N) (M : EndpointOpen k),(∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t=0) → ∀ (p q : Vec k 2),M.test p → M.test q → p 0*q 1-p 1*q 0≠0 →
    ∀ ψ : AddChar k ℂ,ψ≠1 → smallPlaneRows (r:=r) C₀ b₀ P F M ψ →
    fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else genericPart ψ F M.test M.test (front z) (back z)) C b := by
  have a : ∃ (A : ℝ) (b : ℕ),0≤A ∧ (∀ (ok : 7≤r),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)),F.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (M : EndpointOpen k),(∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
      (∀ t,M.test t → eta P t=0) → ∀ ψ : AddChar k ℂ,ψ≠1 → ringChar k≠2 →
      fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (offCurveTerm P F ψ M.test M z)) A b) := by
    by_cases seven : 7≤r
    · obtain ⟨A,b,nn,row⟩ := offCurve_planeRows N r seven (by omega)
      exact ⟨A,b,nn,fun _ k _ _ _ _ P I F hom model M ↦ row k P I F hom model M.test M⟩
    · exact ⟨0,0,le_rfl,fun ok ↦ (seven ok).elim⟩
  obtain ⟨A,d,nn,off⟩ := a
  classical
  let s := if room : 13≤N+r then (singleCurve_planeRows N r wide proper room).choose else 0
  let f := if room : 18≤N+r+min (N-r) 2 then (freeCurve_planeRows N r wide proper room).choose else 0
  let B := max b₀ (max d (max s f))
  let C := max C₀ (max ⌈A⌉₊ 1)
  refine ⟨C+C+C,B+B+B,?_⟩
  intro k _ _ _ _ card odd P F hom full zero model upper I M chart van p q hp hq apart ψ nt target
  have rank (t) (on : M.test t) := (chart t on).1
  have iso := residueMovingKernel_rank P p q apart (rank p hp) (rank q hq) upper
  rw [zero,Nat.sub_zero] at iso
  have bound := (curveFrequencySpace_rank P M.test p q hp hq apart (by omega) (fun h ↦ (by omega : False).elim) rank).2 van
  have transfer {T : Vec k ((N+2)+(N+2)) → Vec k 2 → ℂ} {a : ℝ} {e : ℕ}
      (v : fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (T z)) a e)
      (cap : a≤C) (size : e≤B) := (v.monoConstant cap).enlarge size
  have lowC : C₀≤C := le_max_left ..
  have lowB : b₀≤B := le_max_left ..
  have oneC : 1≤C := (le_max_right ..).trans (le_max_right ..)
  let Row (T : Vec k ((N+2)+(N+2)) → Vec k 2 → ℂ) := fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (T z)) C B
  have ao : Row (offCurveTerm P F ψ M.test M) := by
    by_cases seven : 7≤r
    · exact transfer (off seven k P I F hom model M chart van ψ nt odd)
        ((Nat.le_ceil A).trans (by exact_mod_cast (show ⌈A⌉₊≤C by dsimp [C];omega))) (by dsimp [B];omega)
    · exact transfer (target.1 (by omega)) (by exact_mod_cast lowC) lowB
  have as : Row (singleCurveTerm P F ψ M.test M) := by
    by_cases room : 13≤N+r
    · have out := (singleCurve_planeRows N r wide proper room).choose_spec k P F hom model M.test M rank bound ψ nt odd
      apply transfer out (by exact_mod_cast oneC)
      dsimp only [B,s];rw [dite_eq_left room];omega
    · exact transfer (target.2.1 (by omega) (by omega)) (by exact_mod_cast lowC) lowB
  have af : Row (freeCurveTerm P F ψ M.test M) := by
    by_cases room : 18≤N+r+min (N-r) 2
    · have out := (freeCurve_planeRows N r wide proper room).choose_spec k card P F hom full model M.test M rank van p q hp hq apart bound ψ nt odd
      apply transfer out (by exact_mod_cast oneC)
      dsimp only [B,f];rw [dite_eq_left room];omega
    · exact transfer (target.2.2 (by omega)) (by exact_mod_cast lowC) lowB
  have assembled := fitsFifth_add (add_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg C)) (Nat.cast_nonneg C)
    (fitsFifth_add (Nat.cast_nonneg C) (Nat.cast_nonneg C) ao as) af
  push_cast
  convert assembled using 1
  funext z
  by_cases gone : front (m:=N+2) (n:=N+2) z=0
  · simp [gone]
  · simp only [ite_eq_right gone];exact splitCurveTerms P F ψ M.test M z

end DimensionGrowth.MovingRadical
