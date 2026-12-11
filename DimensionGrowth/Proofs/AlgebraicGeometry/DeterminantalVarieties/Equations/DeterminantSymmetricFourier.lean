/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! Fourier inversion and a correlation identity for a symmetric
nondegenerate finite pairing. For four rank classes the square of
the single spectrum is a combination of the original indicator,
its spectrum, the constant function and the mass at zero. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth

variable {k V : Type} [Field k] [AddCommGroup V] [Fintype V]

def determinantPairedFT (ψ : AddChar k ℂ) (B : V → V → k) (g : V → ℂ) (h : V) : ℂ :=
  ∑ x : V,g x*ψ (B x h)

theorem determinantPaired_inversion (ψ : AddChar k ℂ) (B : V → V → k)
    (sym : ∀ x y,B x y=B y x) (add : ∀ a x y,B a (x+y)=B a x+B a y)
    (N : ℂ) (orth : ∀ w,(∑ a : V,ψ (B a w))=if w=0 then N else 0) (g : V → ℂ) (h : V) :
    determinantPairedFT ψ B (determinantPairedFT ψ B g) h=N*g (-h) := by
  have phase (a x : V) : (g x*ψ (B x a))*ψ (B a h)=g x*ψ (B a (x+h)) := by
    rw [sym x a,add,AddChar.map_add_eq_mul,mul_assoc]
  unfold determinantPairedFT
  simp_rw [Finset.sum_mul,phase]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,orth]
  rw [Finset.sum_eq_single (-h)]
  · simp [mul_comm]
  · intro x _ ne
    simp [show x+h≠0 from fun eq ↦ ne (eq_neg_of_add_eq_zero_left eq)]
  · simp

theorem determinantPaired_squareSpectrum (ψ : AddChar k ℂ) (B : V → V → k)
    (sym : ∀ x y,B x y=B y x) (add : ∀ a x y,B a (x+y)=B a x+B a y)
    (N : ℂ) (orth : ∀ w,(∑ a : V,ψ (B a w))=if w=0 then N else 0)
    (g : V → ℂ) (even : ∀ x,g (-x)=g x) (h : V) :
    N*(∑ x : V,g (x+h)*g x)=determinantPairedFT ψ B (fun x ↦ (determinantPairedFT ψ B g x)^2) h := by
  have expand (a : V) : (determinantPairedFT ψ B g a)^2*ψ (B a h)=
      ∑ x : V,∑ y : V,(g x*g y)*ψ (B a (x+y+h)) := by
    unfold determinantPairedFT
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sym x a,sym y a,add,add,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    ring
  have unique (x : V) : (∑ y : V,(g x*g y)*(if x+y+h=0 then N else 0))=N*(g (x+h)*g x) := by
    rw [Finset.sum_eq_single (-(x+h))]
    · rw [ite_eq_left (by abel : x+-(x+h)+h=0),even]; ring
    · intro y _ off
      have ne : x+y+h≠0 := fun eq ↦ off (by linear_combination (norm:=abel) eq)
      rw [ite_eq_right ne,mul_zero]
    · simp
  symm
  change (∑ a : V,(determinantPairedFT ψ B g a)^2*ψ (B a h))=_
  simp_rw [expand]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,orth]
  exact unique x

theorem determinantPaired_fourClassCorrelation (ψ : AddChar k ℂ) (B : V → V → k)
    (sym : ∀ x y,B x y=B y x) (add : ∀ a x y,B a (x+y)=B a x+B a y)
    (N : ℂ) (orth : ∀ w,(∑ a : V,ψ (B a w))=if w=0 then N else 0)
    (g : V → ℂ) (even : ∀ x,g (-x)=g x) (c β γ z : ℂ)
    (profile : ∀ a,(determinantPairedFT ψ B g a)^2=
      c+β*g a+γ*determinantPairedFT ψ B g a+(if a=0 then z else 0)) (h : V) (nz : h≠0) :
    N*(∑ x : V,g (x+h)*g x)=β*determinantPairedFT ψ B g h+γ*(N*g h)+z := by
  have base : B 0 h=0 := by
    rw [sym]; have eq := add h 0 0
    rw [zero_add] at eq
    exact (add_eq_left.mp eq.symm)
  have expand (a : V) : (determinantPairedFT ψ B g a)^2*ψ (B a h)=
      c*ψ (B a h)+β*(g a*ψ (B a h))+γ*(determinantPairedFT ψ B g a*ψ (B a h))+
        (if a=0 then z else 0) := by
    rw [profile]
    by_cases az : a=0
    · subst a; simp [base]
    · simp [az]; ring
  rw [determinantPaired_squareSpectrum ψ B sym add N orth g even h]
  change (∑ a : V,(determinantPairedFT ψ B g a)^2*ψ (B a h))=_
  simp_rw [expand,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [orth,nz,ite_false,mul_zero,zero_add,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change β*determinantPairedFT ψ B g h+γ*determinantPairedFT ψ B (determinantPairedFT ψ B g) h+z=_
  rw [determinantPaired_inversion ψ B sym add N orth,even]

end DimensionGrowth
