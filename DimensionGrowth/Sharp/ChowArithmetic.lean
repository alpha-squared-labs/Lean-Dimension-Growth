/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowIntersection
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {K : Type} [Field K] [NumberField K] {n r δ d : ℕ}

theorem boundSub {α : Type*} {S T : Set α} {A : ℝ} (sub : S ⊆ T)
    (h : CardBound T A) : CardBound S A :=
  ⟨h.1.subset sub,(Nat.cast_le.mpr (Set.ncard_le_ncard sub h.1)).trans h.2⟩

theorem descendedBound (K : Type) [Field K] [NumberField K] (r M : ℕ) :
    ∃ A > (0:ℝ), ∀ {I : Ideal (Poly K (r+1))} {δ : ℕ},
      IsProjectiveIdeal I → DimDegree I 1 δ → 4 ≤ δ → δ ≤ M →
      ∀ R ≥ (2:ℝ), CardBound (atHeight (idealPoints I) R) (A*R^((1:ℝ)/2)) := by
  choose A pos h using fun i : Fin (M+1) ↦
    fixedDegreeProjectiveCurve_count K r (max 4 i.val) (by omega)
  refine ⟨∑ i, A i,Finset.sum_pos (fun i _ ↦ pos i) Finset.univ_nonempty,?_⟩
  intro I δ pr deg four small R two
  let i : Fin (M+1) := ⟨δ,by omega⟩
  have e : max 4 i.val = δ := max_eq_right four
  have cap := h i I pr (by rw [e];exact deg) R two
  rw [e] at cap
  refine cap.weaken (mul_le_mul ?_ ?_ (Real.rpow_nonneg (by linarith) _)
    (Finset.sum_nonneg fun i _ ↦ (pos i).le))
  · exact Finset.single_le_sum (fun i _ ↦ (pos i).le) (Finset.mem_univ i)
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  have lo : (4:ℝ) ≤ δ := by exact_mod_cast four
  exact (div_le_div_iff₀ (by linarith : (0:ℝ)<δ) (by norm_num : (0:ℝ)<2)).mpr (by linarith)

theorem rationalSubset (I : Ideal (Poly K n)) :
    rational K (I.map (MvPolynomial.map (algebraMap K (Alg K)))) ⊆ idealPoints I := by
  let ι := algebraMap K (Alg K)
  intro x hx g hg
  apply ι.injective
  have ev : eval (extendVec ι x.rep) (MvPolynomial.map ι g) = 0 := hx _ (Ideal.mem_map_of_mem _ hg)
  rw [map_zero]
  exact (MvPolynomial.map_eval ι x.rep g).trans ev

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpChowArithmetic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r M : ℕ), ∃ C > (0:ℝ),
    ∀ {P : Ideal (Poly (Alg K) (r+1))} {d δ : ℕ}, IsProjectiveIdeal P → DimDegree P d δ →
      0 < δ → δ ≤ M → (d = 0 ∨ d = 1 ∧ 4 ≤ δ) →
      ∀ R ≥ (2:ℝ), CardBound (atHeight (rational K P) R) (C*R^((1:ℝ)/2))

theorem Result.sharpChowArithmetic : Claim.sharpChowArithmetic := by
  intro K _ _ r M
  obtain ⟨A,pos,count⟩ := descendedBound K r M
  let C := A + M + (M:ℝ)^2
  have c : A ≤ C := by unfold C; nlinarith [Nat.cast_nonneg (α:=ℝ) M]
  have cp := pos.trans_le c
  refine ⟨C,cp,?_⟩
  intro P d δ pr deg pd le cases R two
  have large := le_mul_of_one_le_right cp.le
    (Real.one_le_rpow (by linarith : 1 ≤ R) (by norm_num : (0:ℝ) ≤ 1/2))
  have trivial (h : (rational K P).Finite ∧ (rational K P).ncard ≤ M + M^2) :
      CardBound (atHeight (rational K P) R) (C*R^((1:ℝ)/2)) := by
    refine boundSub (fun _ h ↦ h.1 : atHeight (rational K P) R ⊆ rational K P)
      ⟨h.1,(Nat.cast_le.mpr h.2).trans (le_trans ?_ large)⟩
    unfold C
    push_cast
    linarith
  rcases cases with rfl|⟨rfl,four⟩
  · obtain ⟨fin,b⟩ := zeroBound K P pr deg
    exact trivial ⟨fin,b.trans (by omega)⟩
  rcases parameterComponent_descent K P pr deg with ⟨I,pi,di,rfl⟩|⟨Q,pq,dq,ne,sub⟩
  · apply boundSub _ ((count pi di four le R two).weaken
      (mul_le_mul_of_nonneg_right c (Real.rpow_nonneg (by linarith) _)))
    exact fun _ h ↦ ⟨rationalSubset I h.1,h.2⟩
  obtain ⟨fin,b⟩ := conjugateBound K P Q pr pq deg dq pd ne sub
  exact trivial ⟨fin,b.trans ((Nat.pow_le_pow_left le 2).trans (Nat.le_add_left _ _))⟩

end DimensionGrowth
