/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FixedShiftPolarPoisson

/-! The frequency support bound is uniform in every linear additive
twist of the physical polar slice, including shifts of its zero mode. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem translatedFrequency_support {m : ℕ} (b : ℕ) : ∃ d, ∀ (k : Type) [Field k]
    [IsAlgClosed k] (S : Set (Vec k m)) (l : Vec k m) (j : ℕ),
    complexity S b → codimAtLeast S j →
    let T := (fun x ↦ x-l) '' S
    complexity T d ∧ codimAtLeast T j := by
  obtain ⟨d,imageBound⟩ := parametrizedImage_complexity m 0 m b 1
  refine ⟨d,?_⟩
  intro k _ _ S l j cs cod T
  let F (i : Fin m) : Poly k (m+0) := X (i.castAdd 0)-C (l i)
  have evalF (x : Vec k m) (t : Vec k 0) : (fun i ↦ eval (Fin.append x t) (F i))=x-l := by
    funext i
    simp only [F,map_sub,eval_X,eval_C,Fin.append_left,Pi.sub_apply]
  have eq : parametrizedImage S F=T := by
    ext z
    constructor
    · rintro ⟨x,hx,t,hit⟩
      exact ⟨x,hx,(evalF x t).symm.trans hit⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,Fin.elim0,evalF x _⟩
  have deg (i) : (F i).totalDegree≤1 := (totalDegree_sub ..).trans (by simp)
  refine ⟨eq ▸ imageBound k S F cs deg,?_⟩
  rcases cod with rfl | ⟨fit,cap⟩
  · exact Or.inl (Set.image_empty _)
  · refine Or.inr ⟨fit,?_⟩
    have dim := parametrizedImage_dimension S F
    rw [eq,Nat.cast_zero,add_zero] at dim
    exact dim.trans cap

theorem polarRows_modulate (m b : ℕ) : ∃ d, ∀ (k : Type) [Field k] [Fintype k]
    (ψ : AddChar k ℂ) (g : Vec k m → ℂ) (table : List (ℝ × ℕ)) (C : ℝ),
    rows (singleFT ψ g) table b C → ∀ l : Vec k m,
    rows (singleFT ψ (fun x ↦ g x * ψ (dot l x))) table d C := by
  obtain ⟨d,shift⟩ := translatedFrequency_support (m:=m) b
  refine ⟨d,?_⟩
  rintro k _ _ ψ g table C ⟨S,classes,cover⟩ l
  let ι := algebraMap k (Alg k)
  let T (a : ℝ × ℕ) := (fun x ↦ x-extendVec ι l) '' S a
  refine ⟨T,fun a ha ↦ shift (Alg k) (S a) (extendVec ι l) a.2 (classes a ha).1 (classes a ha).2,?_⟩
  intro v
  obtain ⟨a,mem,loc,amp⟩ := cover (l+v)
  refine ⟨a,mem,⟨extendVec ι (l+v),loc,?_⟩,?_⟩
  · funext i; simp [ι,extendVec]
  · have add (x : Vec k m) : dot (l+v) x=dot l x+dot v x := by
      simp [dot,add_mul,Finset.sum_add_distrib]
    simpa only [singleFT,add,AddChar.map_add_eq_mul,mul_assoc] using amp

end DimensionGrowth
