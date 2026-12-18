/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticLinearTest
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}


def onOne (h : Vec k n) (P Q : Poly k n) :=
  ∀ x : Vec k n, h ⬝ᵥ x = 0 → eval x P = eval x Q

def onPair (h l : Vec k n) (P Q : Poly k n) :=
  ∀ x : Vec k n, h ⬝ᵥ x = 0 → l ⬝ᵥ x = 0 → eval x P = eval x Q

def compatible (U : Ultrafilter ι) (g : ι → Vec k n) (P : ι → Poly k n) :=
  ∀ᶠ i in U, ∀ᶠ j in U, onPair (g i) (g j) (P i) (P j)

theorem spread.nonzero (esc : spread U g) (hn : 0 < n) : ∀ᶠ i in U, g i ≠ 0 := by
  simpa using esc ⊥ (properRank (by rw [finrank_bot]; exact hn))

theorem spread.third (esc : spread U g) (hn : 3 ≤ n) {h : Vec k n} (ne : h ≠ 0) :
    ∀ᶠ i in U, ∀ᶠ j in U, h ∉ ((k ∙ g i) ⊔ (k ∙ g j) : Submodule k _) := by
  filter_upwards [esc (k ∙ h) (properRank (by rw [finrank_span_singleton ne];omega))] with i first
  have small : finrank k ((k ∙ h) ⊔ (k ∙ g i) : Submodule k _) < n := by rw [twoSpan ne first];omega
  filter_upwards [esc _ (properRank small)] with j last
  intro inside
  obtain ⟨u,ui,v,vj,eq⟩ := Submodule.mem_sup.mp inside
  have vi : v ∈ ((k ∙ h) ⊔ (k ∙ g i) : Submodule k _) := by
    rw [show v = h-u by rw [←eq,add_sub_cancel_left]]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right ui)
  have z := Submodule.disjoint_def.mp (lineDisjoint last) v vi vj
  have hi : h ∈ k ∙ g i := by simpa only [z,add_zero] using (eq ▸ (show u+v ∈ k ∙ g i from
    by rw [z,add_zero]; exact ui))
  exact ne (Submodule.disjoint_def.mp (lineDisjoint first) h (Submodule.mem_span_singleton_self _) hi)

theorem pairDivide [Infinite k] {h l : Vec k n} {P Q : Poly k n} {d : ℕ}
    (nh : h ≠ 0) (out : l ∉ k ∙ h) (p : P.totalDegree ≤ d+1) (q : Q.totalDegree ≤ d+1)
    (same : onPair h l P Q) :
    ∃ R : Poly k n, R.totalDegree ≤ d ∧
      ∀ x, l ⬝ᵥ x = 0 → eval x Q - eval x P = h ⬝ᵥ x * eval x R := by
  obtain ⟨v,mem,nz⟩ := separate out
  let w := (l ⬝ᵥ v)⁻¹ • v
  have hw : h ⬝ᵥ w = 0 := by
    unfold w;rw [dotProduct_smul,mem h (Submodule.mem_span_singleton_self _),smul_zero]
  have lw : l ⬝ᵥ w = 1 := by unfold w;rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ nz]
  let L : Vec k n →ₗ[k] Vec k n := LinearMap.id - (dotProductEquiv k _ l).smulRight w
  have val (x) : L x = x-(l ⬝ᵥ x) • w := rfl
  let G := linearPullback L (Q-P)
  have size : G.totalDegree ≤ d+1 :=
    (linearPullback_totalDegree_le L _).trans ((totalDegree_sub ..).trans (max_le q p))
  obtain ⟨R,eq⟩ := linForm_dvd_of_vanish h nh G (by
    intro x hx
    unfold G
    rw [eval_linearPullback,map_sub,sub_eq_zero]
    apply (same _ _ _).symm
    · rw [val,dotProduct_sub,dotProduct_smul,hw,smul_zero,hx,sub_zero]
    · rw [val,dotProduct_sub,dotProduct_smul,lw,smul_eq_mul,mul_one,sub_self])
  refine ⟨R,?_,?_⟩
  · by_cases z : R=0
    · simp [z]
    rw [eq,totalDegree_mul_of_isDomain (linNz nh) z,linDeg nh] at size
    omega
  intro x hx
  have e := congrArg (eval x) eq
  unfold G at e
  rwa [eval_linearPullback,val,hx,zero_smul,sub_zero,map_sub,map_mul,evLin] at e

theorem pairCancel [Infinite k] {h l r : Vec k n} {P Q R B C : Poly k n}
    (out : h ∉ ((k ∙ l) ⊔ (k ∙ r) : Submodule k _))
    (one : ∀ x, l ⬝ᵥ x = 0 → eval x Q - eval x P = h ⬝ᵥ x * eval x B)
    (two : ∀ x, r ⬝ᵥ x = 0 → eval x R - eval x P = h ⬝ᵥ x * eval x C)
    (same : onPair l r Q R) : onPair l r B C := by
  intro x hx hy
  rw [←sub_eq_zero,←map_sub]
  apply cancelLinear out
  · intro z hz
    have zl := hz l (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    have zr := hz r (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    rw [map_sub,mul_sub,← one _ zl,← two _ zr,same _ zl zr,sub_self]
  intro a ha
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,hx,hy,smul_zero,smul_zero,zero_add]

end DimensionGrowth.SharpTest

