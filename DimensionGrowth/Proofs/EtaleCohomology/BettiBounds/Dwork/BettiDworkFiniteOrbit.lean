/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiCoordinateTorusTrace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! The trace of a weighted finite Frobenius orbit matrix is the sum of
the weights along its fixed orbits. The degree-m extension is the exact
fixed locus of the mth Frobenius power in any common overfield. -/
@[expose] public noncomputable section
open Finset Polynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

def dworkOrbitMatrix {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (σ : I → I) (w : I → R) : Matrix I I R :=
  Matrix.of (fun x y ↦ if σ x=y then w x else 0)

theorem dworkOrbitMatrix_pow {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (σ : I → I) (w : I → R) (n : ℕ) (x y : I) :
    (dworkOrbitMatrix σ w^n) x y = if σ^[n] x=y then ∏ j∈range n,w (σ^[j] x) else 0 := by
  induction n generalizing x y with
  | zero => by_cases eq : x=y <;> simp [Matrix.one_apply,eq]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    rw [sum_eq_single (σ^[n] x),ih]
    · rw [prod_range_succ,Function.iterate_succ_apply']
      by_cases eq : σ (σ^[n] x)=y <;> simp [dworkOrbitMatrix,eq]
    · intro z _ ne; rw [ih,if_neg (Ne.symm ne),zero_mul]
    · simp

theorem dworkOrbitMatrix_trace {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (σ : I → I) (w : I → R) (n : ℕ) :
    (dworkOrbitMatrix σ w^n).trace=∑ x∈univ.filter (fun x ↦ σ^[n] x=x),∏ j∈range n,w (σ^[j] x) := by
  simp [Matrix.trace,dworkOrbitMatrix_pow,sum_filter]

theorem dworkFiniteField_fixed {E F : Type} [Field E] [Fintype E] [Field F]
    (e : E →+* F) (x : F) : x^Fintype.card E=x ↔ ∃ a,e a=x := by
  constructor
  · intro h
    let P := (X^(Fintype.card E)-X : Polynomial E)
    have split : P.Splits := by
      simpa [P] using (FiniteField.isSplittingField_sub E E).splits
    have nz : P.map e≠0 := Polynomial.map_ne_zero (X_pow_sub_X_ne_zero Fintype.one_lt_card)
    have mem : x∈(P.map e).roots := (mem_roots nz).mpr (by simp [P,IsRoot,h])
    rw [split.roots_map,Multiset.mem_map] at mem
    obtain ⟨a,_,eq⟩ := mem
    exact ⟨a,eq⟩
  · rintro ⟨a,rfl⟩
    rw [←map_pow,FiniteField.pow_card]

def dworkTorusFrobMap {J F : Type} [Field F] (q : ℕ) (x : J → Fˣ) : J → Fˣ := fun j ↦ x j^q

theorem dworkTorusFrobMap_iterate {J F : Type} [Field F] (q n : ℕ) (x : J → Fˣ) (j : J) :
    ((dworkTorusFrobMap q)^[n] x) j=x j^(q^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; simp only [dworkTorusFrobMap,ih,pow_succ, pow_mul]

def dworkTorusEmbed {J E F : Type} [Field E] [Field F] (e : E →+* F) (x : J → Eˣ) : J → Fˣ :=
  fun j ↦ Units.map e.toMonoidHom (x j)

theorem dworkTorus_fixed {J E F : Type} [Field E] [Fintype E] [Field F] (e : E →+* F)
    (q m : ℕ) (size : Fintype.card E=q^m) (x : J → Fˣ) :
    (dworkTorusFrobMap q)^[m] x=x ↔ ∃ y,dworkTorusEmbed e y=x := by
  constructor
  · intro fixed
    have point (j : J) : ∃ a,e a=(x j:F) := by
      apply (dworkFiniteField_fixed e _).mp
      have t := congrArg (fun z : J → Fˣ ↦ (z j:F)) fixed
      simpa [size,dworkTorusFrobMap_iterate] using t
    choose a ha using point
    have nz (j : J) : a j≠0 := by
      intro z
      exact (x j).ne_zero (by simpa [z] using (ha j).symm)
    exact ⟨fun j ↦ Units.mk0 (a j) (nz j),funext (fun j ↦ Units.ext (ha j))⟩
  · rintro ⟨y,rfl⟩
    funext j
    apply Units.ext
    simp [dworkTorusFrobMap_iterate,dworkTorusEmbed,←size,←map_pow,FiniteField.pow_card]

end DimensionGrowth.BettiPhaseGraph
