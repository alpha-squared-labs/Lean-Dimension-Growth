/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffinePhaseTraces
import StacksFrontier.AlgebraicGeometry.ProjectiveChart.Dehomogenization
import Mathlib.Tactic

/-! Simultaneous graph charts for finite-field affine sections. The
eliminated coordinates are affine functions of the surviving ones and
the marked Kummer coordinate is among the latter. Codimension zero
includes the entire initial chart. -/
@[expose] public noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k : Type} [Field k] {d c : ℕ}

structure AffineFlagPhase (k : Type) [Field k] (d c : ℕ) where
  phase : MvPolynomial (Fin c ⊕ Fin d) k
  eliminated : Fin c → Poly k d
  linear (i : Fin c) : (eliminated i).totalDegree ≤ 1
  marked : Option (Fin d)

namespace AffineFlagPhase
variable (P : AffineFlagPhase k d c)

def restricted := aeval (Sum.elim P.eliminated X) P.phase

theorem restricted_degree : P.restricted.totalDegree ≤ P.phase.totalDegree := by
  apply totalDegree_aeval_le _ _ P.phase
  rintro (i|i)
  · exact P.linear i
  · simp

variable (E : Type) [Field E] [Algebra k E]

def point (y : Vec E d) : (Fin c ⊕ Fin d) → E :=
  Sum.elim (fun i ↦ aeval y (P.eliminated i)) y

def locus (x : (Fin c ⊕ Fin d) → E) : Prop :=
  ∀ i, x (.inl i) = aeval (x ∘ Sum.inr) (P.eliminated i)

def points : Vec E d ≃ {x // P.locus E x} where
  toFun y := ⟨P.point E y,fun _ ↦ rfl⟩
  invFun x := x.val ∘ Sum.inr
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | inl j => exact (x.property j).symm
    | inr j => rfl

theorem point_eval (y : Vec E d) : aeval (P.point E y) P.phase=aeval y P.restricted := by
  rw [restricted,comp_aeval_apply]
  apply congrArg (fun x ↦ aeval x P.phase)
  funext i
  cases i <;> simp [point]

variable [Fintype E] [FiniteDimensional k E]

def pointSum (ψ : AddChar k ℂ) :=
  ∑ x : {x // P.locus E x}, ψ (Algebra.trace k E (aeval x.val P.phase)) *
    (match P.marked with | none => 1 | some j => (quadraticChar E (x.val (.inr j)):ℂ))

theorem pointSum_eq (ψ : AddChar k ℂ) :
    P.pointSum E ψ=affineFieldPhaseSum ψ P.restricted P.marked E := by
  classical
  unfold pointSum
  rw [←(P.points E).sum_comp]
  apply sum_congr rfl
  intro y _
  change ψ (Algebra.trace k E (aeval (P.point E y) P.phase))*_ = _
  rw [P.point_eval]
  cases P.marked <;> rfl

variable [Fintype k]

def extensionSum (ψ : AddChar k ℂ) (n : ℕ) : ℂ :=
  letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let E := FiniteField.Extension k (ringChar k) (n+1)
  letI := Fintype.ofFinite E
  P.pointSum E ψ

theorem extensionSum_eq (ψ : AddChar k ℂ) (n : ℕ) :
    P.extensionSum ψ n=affineExtensionTrace ψ P.restricted P.marked (n+1) := by
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let E := FiniteField.Extension k (ringChar k) (n+1)
  let := Fintype.ofFinite E
  exact P.pointSum_eq E ψ
end AffineFlagPhase
end DimensionGrowth.BettiPhaseGraph
