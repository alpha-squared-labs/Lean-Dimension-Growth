/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.VeroneseConeCodimension
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! The six coordinates of a ternary square are the upper triangular
entries of a symmetric matrix. Its two-by-two minors cut out the actual
parametrized set over any algebraically closed field. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n v : ℕ}

private def pairSlot : Fin 3 → Fin 3 → Fin 6 := ![![0,1,2],![1,3,4],![2,4,5]]

private theorem slot_symm (i j : Fin 3) : pairSlot i j=pairSlot j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem products_slot (a b c : k) (i j : Fin 3) :
    (![a^2,a*b,a*c,b^2,b*c,c^2] : Vec k 6) (pairSlot i j)=![a,b,c] i*![a,b,c] j := by
  fin_cases i <;> fin_cases j <;> simp [pairSlot,pow_two,mul_comm]

private theorem read_products (x : Vec k 6) (w : Vec k 3)
    (values : ∀ i j,x (pairSlot i j)=w i*w j) :
    x=![w 0^2,w 0*w 1,w 0*w 2,w 1^2,w 1*w 2,w 2^2] := by
  funext i
  fin_cases i
  · simpa [pairSlot,pow_two] using values 0 0
  · exact values 0 1
  · exact values 0 2
  · simpa [pairSlot,pow_two] using values 1 1
  · exact values 1 2
  · simpa [pairSlot,pow_two] using values 2 2

private theorem square_of_minors [IsAlgClosed k] (x : Vec k 6)
    (van : ∀ i j l m,x (pairSlot i l)*x (pairSlot j m)=x (pairSlot i m)*x (pairSlot j l)) :
    ∃ a b c : k,x=![a^2,a*b,a*c,b^2,b*c,c^2] := by
  by_cases unit : ∃ i,x (pairSlot i i)≠0
  · obtain ⟨i,ni⟩ := unit
    obtain ⟨a,root⟩ := IsAlgClosed.exists_pow_nat_eq (x (pairSlot i i)) (by decide : 0<2)
    have na : a≠0 := fun h ↦ ni (by simpa [h] using root.symm)
    let w (j : Fin 3) := x (pairSlot i j)/a
    refine ⟨w 0,w 1,w 2,read_products x w (fun j m ↦ ?_)⟩
    have eq := van i j i m
    rw [slot_symm j i,←root] at eq
    dsimp only [w]
    field_simp
    linear_combination eq
  · push Not at unit
    refine ⟨0,0,0,read_products x (0 : Vec k 3) (fun i j ↦ ?_)⟩
    have eq := van i j i j
    rw [unit,zero_mul,slot_symm j i] at eq
    exact (mul_self_eq_zero.mp eq.symm).trans (zero_mul _).symm

/-- All original-coordinate two-by-two minors of the symmetric matrix
with upper entries J x in the order A²,AB,AC,B²,BC,C². -/
@[no_expose] def veroneseMinor (J : Vec k n →ₗ[k] Vec k 6) (i j l m : Fin 3) : Poly k n :=
  let q (u v : Fin 3) := linearPullback J (X (pairSlot u v))
  q i l*q j m-q i m*q j l

private theorem minor_eval (J : Vec k n →ₗ[k] Vec k 6) (x : Vec k n) (i j l m : Fin 3) :
    eval x (veroneseMinor J i j l m)=(J x) (pairSlot i l)*(J x) (pairSlot j m)-
      (J x) (pairSlot i m)*(J x) (pairSlot j l) := by
  simp [veroneseMinor,eval_linearPullback]

theorem veronesePreimage_iff_minors [IsAlgClosed k] (J : Vec k n →ₗ[k] Vec k 6) (x : Vec k n) :
    (∃ a b c : k,J x=![a^2,a*b,a*c,b^2,b*c,c^2]) ↔ ∀ i j l m,eval x (veroneseMinor J i j l m)=0 := by
  constructor
  · rintro ⟨a,b,c,eq⟩ i j l m
    rw [minor_eval,eq,products_slot,products_slot,products_slot,products_slot]
    ring
  · intro all
    exact square_of_minors (J x) fun i j l m ↦ sub_eq_zero.mp ((minor_eval J x i j l m).symm.trans (all i j l m))

theorem veronesePreimage_algebraicSet [IsAlgClosed k] (J : Vec k n →ₗ[k] Vec k 6) :
    algebraicSet {x : Vec k n | ∃ a b c : k,J x=![a^2,a*b,a*c,b^2,b*c,c^2]} := by
  apply le_antisymm _ (zeroLocus_vanishingIdeal_le _)
  intro x hx
  apply (veronesePreimage_iff_minors J x).mpr
  intro i j l m
  apply hx
  intro y hy
  exact (veronesePreimage_iff_minors J y).mp hy i j l m

theorem veroneseFrame_algebraicSet [IsAlgClosed k] (L : Vec k n ≃ₗ[k] (Vec k v × Vec k 6)) :
    algebraicSet {x : Vec k n | ∃ a b c : k,(L x).2=![a^2,a*b,a*c,b^2,b*c,c^2]} :=
  veronesePreimage_algebraicSet ((LinearMap.snd k (Vec k v) (Vec k 6)).comp L.toLinearMap)

theorem veroneseCone_algebraicSet [IsAlgClosed k] {S : Set (Vec k n)} (model : veroneseCone S) :
    algebraicSet S := by
  obtain ⟨v,L,rfl⟩ := model
  exact veroneseFrame_algebraicSet L

end DimensionGrowth
