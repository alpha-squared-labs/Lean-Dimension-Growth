/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptLocallyClosed
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationConstantGraph

/-! A common complexity budget for the original determinant pencil on its
whole principal open, before choosing the residue field or coefficients. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RatioLeray
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase

private theorem chartComplexity {K : Type} [Field K] {n b : ℕ} (h : n ≤ b) (positive : 1 ≤ b)
    (U : Chart K n) (tests : U.bounded b) : complexity U.carrier b :=
  ⟨h,[U],by simpa using positive,by simpa,by simp⟩

/-- Over a principal open D ≠ 0, the graph of a fraction with an invertible
denominator Q uses the same degree budget as the equation zQ=N. -/
theorem principalFractionGraph_complexity {K : Type} [Field K] {n b : ℕ}
    (arity : n+1 ≤ b) (two : 2 ≤ b) (D Q N : Poly K n)
    (f : Vec K n → K) (degD : D.totalDegree ≤ b) (degQ : 1 + Q.totalDegree ≤ b)
    (degN : N.totalDegree ≤ b) (un : ∀ x, eval x D ≠ 0 → eval x Q ≠ 0)
    (rep : ∀ x, eval x D ≠ 0 → f x * eval x Q = eval x N) :
    complexity (functionGraph {x | eval x D ≠ 0} f) b := by
  let j := rename (Fin.castAdd 1 : Fin n → Fin (n+1)) (R:=K)
  let e := X (Fin.last n) * j Q - j N
  let U : Chart K (n+1) := ⟨[e],[j D]⟩
  have dg : e.totalDegree ≤ b := (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans ((Nat.add_le_add (by simp : (X (Fin.last n) : Poly K (n+1)).totalDegree ≤ 1)
      (totalDegree_rename_le ..)).trans degQ)) ((totalDegree_rename_le ..).trans degN))
  have bd : U.bounded b := by
    refine ⟨two,?_⟩
    intro F mem
    rcases (show F = e ∨ F = j D by simpa [U] using mem) with rfl | rfl
    · exact dg
    · exact (totalDegree_rename_le ..).trans degD
  have eq : functionGraph {x | eval x D ≠ 0} f = U.carrier := by
    ext z
    let x := fun i : Fin n ↦ z (i.castAdd 1)
    have ev (F : Poly K n) : eval z (j F) = eval x F := eval_rename ..
    change (eval x D ≠ 0 ∧ z (Fin.last n) = f x) ↔
      (∀ F ∈ [e], eval z F = 0) ∧ ∀ F ∈ [j D], eval z F ≠ 0
    simp only [List.mem_singleton,forall_eq,e,map_sub,map_mul,eval_X,ev,sub_eq_zero]
    exact ⟨fun ⟨h,v⟩ ↦ ⟨v ▸ rep x h,h⟩,fun ⟨v,h⟩ ↦ ⟨h,mul_right_cancel₀ (un x h) (v.trans (rep x h).symm)⟩⟩
  rw [eq]
  exact chartComplexity arity (by omega) U bd

/-- Both function graphs and the determinant open have complexity at most
nine, with the original functions regular there. This bound is uniform in
the field, pencil and the two frequencies. -/
theorem determinantPencil_bounded_nine {k : Type} [Field k] (P : Pencil (Alg k) 6)
    (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) : (determinantPencilFibre (k:=k) P ν l).bounded 9 := by
  let K := Alg k
  let D := (pencilPolynomial P).det
  let N := pencilNumerator P ν l
  let f := pencilPhase P ν l
  obtain ⟨hd,hn,gr⟩ := determinantPencil_originalGraph (k:=k) P ν l
  have rep (x : Vec K 2) (hx : eval x D ≠ 0) : f x * eval x D = eval x N :=
    (mul_comm ..).trans ((gr x hx _).mp rfl)
  let U : Chart K 2 := ⟨[],[D]⟩
  have eq : {x : Vec K 2 | eval x D ≠ 0} = U.carrier := by ext; simp [U,Chart.carrier]
  have base : complexity {x : Vec K 2 | eval x D ≠ 0} 9 := by
    rw [eq]
    exact chartComplexity (by decide) (by decide) U ⟨by change 0+1 ≤ 9; decide,by simpa [U] using hd.trans (by decide : 6 ≤ 9)⟩
  have back0 (x : Vec K 2) : back (m:=0) (n:=2) x = x :=
    funext fun i ↦ congrArg x (Fin.ext (Nat.zero_add i.val))
  change complexity {x : Vec K 2 | eval (back (m:=0) (n:=2) x) D ≠ 0} 9 ∧
    complexity (functionGraph {x | eval (back (m:=0) (n:=2) x) D ≠ 0} (fun x ↦ f (back (m:=0) x))) 9 ∧
    complexity (functionGraph {x | eval (back (m:=0) (n:=2) x) D ≠ 0} (fun x ↦ eval (back (m:=0) x) D)) 9 ∧
    regOn {x | eval (back (m:=0) (n:=2) x) D ≠ 0} (fun x ↦ f (back (m:=0) x)) ∧
    regOn {x | eval (back (m:=0) (n:=2) x) D ≠ 0} (fun x ↦ eval (back (m:=0) x) D) ∧
    ∀ x : Vec K 2, eval (back (m:=0) (n:=2) x) D ≠ 0 → eval (back (m:=0) x) D ≠ 0
  simp only [back0]
  refine ⟨base,principalFractionGraph_complexity (by decide) (by decide) D D N f (hd.trans (by decide)) (by dsimp only [D]; omega) hn
    (fun _ h ↦ h) rep,principalFractionGraph_complexity (by decide) (by decide) D 1 D _ (hd.trans (by decide)) (by simp) (hd.trans (by decide))
    (by simp) (by simp),?_,?_,fun _ h ↦ h⟩
  · exact fun x hx ↦ ⟨N,D,hx,fun y hy _ ↦ rep y hy⟩
  · exact fun x _ ↦ ⟨D,1,by simp,fun y _ _ ↦ by simp⟩

end DimensionGrowth.RatioLeray
