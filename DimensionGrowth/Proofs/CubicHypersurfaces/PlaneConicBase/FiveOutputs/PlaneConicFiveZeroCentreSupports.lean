/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveZeroCentreChart
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Uniform base-parameter supports for the exceptional centre and for
the further vanishing of its ternary quadric level. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The four mixed output frequencies are determined by one scalar and
the displacement. The remaining conic frequency is free, and its special
value cuts the base support by one more dimension. -/
theorem planeConicFive_zeroCentreSupports :
    ∃ c : ℕ,∀ (k : Type) [Field k] [IsAlgClosed k] (P : Poly k 4), P.totalDegree≤2 →
      ∃ V W : Set (Vec k (4+5)),complexity V c ∧ complexity W c ∧
        codimAtLeast V 3 ∧ codimAtLeast W 4 ∧ ∀ (p : Vec k 4) (v : Vec k 5) (U : k),
        (∀ j : Fin 4,v j.succ= -U*(p 0*p j)) → Fin.append p v∈V ∧
        (v 0+U*eval p P=0 → Fin.append p v∈W) := by
  obtain ⟨c₁,image₁⟩ := parametrizedImage_complexity 4 2 9 5 3
  obtain ⟨c₂,image₂⟩ := parametrizedImage_complexity 4 1 9 5 3
  refine ⟨max c₁ c₂,?_⟩
  intro k _ _ P deg
  let whole : Chart k 4 := ⟨[],[]⟩
  have cx : complexity (Set.univ : Set (Vec k 4)) 5 :=
    ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  let Xp (n : ℕ) (j : Fin 4) : Poly k (4+n) := X (j.castAdd n)
  let T (n : ℕ) [NeZero n] : Poly k (4+n) := X ((0 : Fin n).natAdd 4)
  let mixed (n : ℕ) [NeZero n] (j : Fin 4) := -(T n*(Xp n 0*Xp n j))
  let F (n : ℕ) [NeZero n] (first : Poly k (4+n)) := Fin.append (Xp n) (Fin.cons first (mixed n))
  have degree (n : ℕ) [NeZero n] (g : Poly k (4+n)) (hg : g.totalDegree≤3) (i : Fin (4+5)) :
      ((F n g) i).totalDegree≤3 := by
    cases i using Fin.addCases with
    | left i => simp [F,Xp]
    | right i =>
      rw [show F n g (i.natAdd 4)=_ from Fin.append_right ..]
      cases i using Fin.cases with
      | zero => exact hg
      | succ i =>
        change (-(T n*(Xp n 0*Xp n i))).totalDegree≤3
        rw [totalDegree_neg]
        apply (totalDegree_mul ..).trans
        exact Nat.add_le_add (totalDegree_X ..).le ((totalDegree_mul ..).trans
          (Nat.add_le_add (totalDegree_X ..).le (totalDegree_X ..).le))
  let free : Poly k (4+2) := X ((1:Fin 2).natAdd 4)
  let fixed : Poly k (4+1) := -(T 1*rename (Fin.castAdd 1) P)
  let V := parametrizedImage (Set.univ : Set (Vec k 4)) (F 2 free)
  let W := parametrizedImage (Set.univ : Set (Vec k 4)) (F 1 fixed)
  have df : free.totalDegree≤3 := (totalDegree_X ..).le.trans (by decide)
  have ds : fixed.totalDegree≤3 := by
    rw [show fixed= -(T 1*rename (Fin.castAdd 1) P) from rfl,totalDegree_neg]
    exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X ..).le ((totalDegree_rename_le ..).trans deg))
  have small (a : ℕ) [NeZero a] (g : Poly k (4+a)) :
      affineDim (parametrizedImage (Set.univ : Set (Vec k 4)) (F a g))≤((4+a:ℕ):WithBot ℕ∞) :=
    (parametrizedImage_dimension Set.univ _).trans_eq (by rw [affineDim_univ,Nat.cast_add])
  refine ⟨V,W,(image₁ k _ _ cx (degree 2 free df)).enlarge (le_max_left ..),
    (image₂ k _ _ cx (degree 1 fixed ds)).enlarge (le_max_right ..),Or.inr ⟨by decide,small ..⟩,
    Or.inr ⟨by decide,small ..⟩,?_⟩
  intro p v U relation
  have point (a : ℕ) [NeZero a] (t : Vec k a) (g : Poly k (4+a)) (hs : t 0=U)
      (ev : eval (Fin.append p t) g=v 0) :
      Fin.append p v∈parametrizedImage (Set.univ : Set (Vec k 4)) (F a g) := by
    refine ⟨p,Set.mem_univ _,t,funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left i => simp [F,Xp]
    | right i =>
      simp only [F,Fin.append_right]
      cases i using Fin.cases with
      | zero => exact ev
      | succ i => simp [mixed,T,Xp,hs,relation]
  refine ⟨point 2 ![U,v 0] free rfl (by simp only [free,eval_X,Fin.append_right];rfl),fun special ↦ ?_⟩
  apply point 1 ![U] fixed rfl
  simp only [fixed,T,map_neg,map_mul,eval_X,Fin.append_right,eval_rename,Function.comp_def,Fin.append_left,Matrix.cons_val_zero]
  linear_combination -special

end DimensionGrowth
