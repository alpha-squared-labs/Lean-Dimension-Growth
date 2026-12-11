/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffinePhaseTraces

/-! The determinant degree of an L-function is additive on disjoint
coordinate strata. The numerator and denominator may share factors. -/
@[expose] public noncomputable section
open Polynomial Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem HasRationalPhaseL.add {S T : ℕ → ℂ} {P Q A B : ℂ[X]}
    (s : HasRationalPhaseL S P Q) (t : HasRationalPhaseL T A B) :
    HasRationalPhaseL (S+T) (P*A) (Q*B) := by
  obtain ⟨p,q,h⟩ := s
  obtain ⟨a,b,g⟩ := t
  have add : phaseTraceSeries (S+T)=phaseTraceSeries S+phaseTraceSeries T := by
    ext n; simp [phaseTraceSeries]
  refine ⟨by simp [p,a],by simp [q,b],?_⟩
  rw [add,derivative_mul,derivative_mul]
  simp only [Polynomial.coe_mul,Polynomial.coe_add]
  linear_combination (A:PowerSeries ℂ)*(B:PowerSeries ℂ)*h + (P:PowerSeries ℂ)*(Q:PowerSeries ℂ)*g

theorem HasRationalPhaseL.neg {S : ℕ → ℂ} {P Q : ℂ[X]} (s : HasRationalPhaseL S P Q) :
    HasRationalPhaseL (-S) Q P := by
  obtain ⟨p,q,h⟩ := s
  have neg : phaseTraceSeries (-S) = -phaseTraceSeries S := by ext n; simp [phaseTraceSeries]
  refine ⟨q,p,?_⟩
  rw [neg]
  linear_combination -h

theorem HasRationalPhaseL.congr_pos {S T : ℕ → ℂ} {P Q : ℂ[X]} (s : HasRationalPhaseL S P Q)
    (eq : ∀ n,S (n+1)=T (n+1)) : HasRationalPhaseL T P Q := by
  have same : phaseTraceSeries S=phaseTraceSeries T := by ext n; simp [phaseTraceSeries,eq]
  exact ⟨s.1,s.2.1,same ▸ s.2.2⟩

theorem PhaseEulerDegreeBound.add {S T : ℕ → ℂ} {b c : ℕ}
    (s : PhaseEulerDegreeBound S b) (t : PhaseEulerDegreeBound T c) :
    PhaseEulerDegreeBound (S+T) (b+c) := by
  obtain ⟨P,Q,h,e⟩ := s
  obtain ⟨A,B,g,f⟩ := t
  have nz (R : ℂ[X]) (unit : R.coeff 0=1) : R≠0 := by rintro rfl; simp at unit
  refine ⟨P*A,Q*B,h.add g,?_⟩
  rw [natDegree_mul (nz P h.1) (nz A g.1),natDegree_mul (nz Q h.2.1) (nz B g.2.1)]
  push_cast
  rw [show (P.natDegree:ℤ)+A.natDegree-(Q.natDegree+B.natDegree)=
    (P.natDegree-Q.natDegree : ℤ)+(A.natDegree-B.natDegree : ℤ) by ring]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add e f)

theorem PhaseEulerDegreeBound.zero : PhaseEulerDegreeBound 0 0 := by
  refine ⟨1,1,⟨by simp,by simp,?_⟩,by simp⟩
  have vanish : phaseTraceSeries 0=0 := by ext; simp [phaseTraceSeries]
  simp [vanish]

theorem PhaseEulerDegreeBound.sum {ι : Type} (I : Finset ι) (S : ι → ℕ → ℂ) (b : ι → ℕ)
    (bounds : ∀ i∈I, PhaseEulerDegreeBound (S i) (b i)) :
    PhaseEulerDegreeBound (∑ i∈I,S i) (∑ i∈I,b i) := by
  induction I using Finset.induction_on with
  | empty => simpa using PhaseEulerDegreeBound.zero
  | insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (bounds i (mem_insert_self ..)).add (ih (fun j hj ↦ bounds j (mem_insert_of_mem hj)))

end DimensionGrowth.BettiPhaseGraph
