/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiSmallTorusDegrees
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiEulerPowerTraces
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiLineEulerDegree
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiSmallTorusDegrees

/-! Independent coordinates multiply the extension traces. Their signed
L-degrees multiply with the sign dictated by the logarithmic derivative. -/
@[expose] public noncomputable section
open Polynomial Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

private def realizesDegree (S : ℕ → ℂ) (e : ℤ) : Prop :=
  ∃ P Q : ℂ[X], HasRationalPhaseL S P Q ∧ (P.natDegree:ℤ)-Q.natDegree=e

private theorem realizesDegree.add {S T : ℕ → ℂ} {a b : ℤ} (s : realizesDegree S a)
    (t : realizesDegree T b) : realizesDegree (S+T) (a+b) := by
  obtain ⟨P,Q,h,rfl⟩ := s
  obtain ⟨A,B,g,rfl⟩ := t
  have nz (p : ℂ[X]) (h : p.coeff 0=1) : p≠0 := by rintro rfl; simp at h
  refine ⟨_,_,h.add g,?_⟩
  rw [natDegree_mul (nz P h.1) (nz A g.1),natDegree_mul (nz Q h.2.1) (nz B g.2.1)]
  push_cast; ring

private theorem realizesDegree.neg {S : ℕ → ℂ} {a : ℤ} (s : realizesDegree S a) :
    realizesDegree (-S) (-a) := by
  obtain ⟨P,Q,h,rfl⟩ := s
  exact ⟨_,_,h.neg,by ring⟩

private theorem realizesDegree.sumModes {I : Type} (s : Finset I) (a : I → ℂ) (nz : ∀ i ∈ s,a i≠0) :
    realizesDegree (∑ i∈s,fun n : ℕ ↦ a i^n) (-(s.card:ℤ)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.cast_zero,neg_zero,sum_empty]
    exact ⟨1,1,⟨by simp,by simp,by ext; simp [phaseTraceSeries]⟩,by simp⟩
  | insert i s fresh ih =>
    have mode : realizesDegree (fun n : ℕ ↦ a i^n) (-1) :=
      ⟨1,pointFactor (a i),linearDenominator _ _ (fun _ ↦ rfl),by rw [pointFactor_degree _ (nz i (mem_insert_self ..))]; simp⟩
    rw [sum_insert fresh,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
    convert mode.add (ih (fun j hj ↦ nz j (mem_insert_of_mem hj))) using 1; ring

private theorem productModes (P A : ℂ[X]) (p : P.coeff 0=1) (a : A.coeff 0=1) :
    realizesDegree (fun n ↦ reciprocalPowerSum P n*reciprocalPowerSum A n) (-(P.natDegree:ℤ)*A.natDegree) := by
  let z (i : P.reverse.roots × A.reverse.roots) : ℂ := (i.1:ℂ)*(i.2:ℂ)
  have all := realizesDegree.sumModes univ z (fun i _ ↦ mul_ne_zero (reverse_root_ne_zero P p _) (reverse_root_ne_zero A a _))
  have card (p : ℂ[X]) (h : p.coeff 0=1) : Fintype.card p.reverse.roots=p.natDegree := by
    have eq := reciprocalPowerSum_zero p h
    simp only [reciprocalPowerSum,pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at eq
    exact_mod_cast eq
  have eq : (∑ i,fun n : ℕ ↦ z i^n)=(fun n ↦ reciprocalPowerSum P n*reciprocalPowerSum A n) := by
    funext n
    simp only [Finset.sum_apply,Fintype.sum_prod_type,z,mul_pow,reciprocalPowerSum,sum_mul,mul_sum]
    exact Finset.sum_comm
  rw [eq,card_univ,Fintype.card_prod,card P p,card A a,Nat.cast_mul] at all
  simpa only [neg_mul] using all

/-- Multiplication of the trace sequences (as for a product of independent
coordinates) multiplies the bounds for the absolute signed degree. -/
theorem PhaseEulerDegreeBound.mul {S T : ℕ → ℂ} {b c : ℕ}
    (s : PhaseEulerDegreeBound S b) (t : PhaseEulerDegreeBound T c) :
    PhaseEulerDegreeBound (S*T) (b*c) := by
  obtain ⟨P,Q,h,e⟩ := s
  obtain ⟨A,B,g,f⟩ := t
  have pp := productModes P A h.1 g.1
  have qq := productModes Q B h.2.1 g.2.1
  have pq := productModes P B h.1 g.2.1
  have qp := productModes Q A h.2.1 g.1
  obtain ⟨R,V,rat,deg⟩ := ((qq.add pp).add pq.neg).add qp.neg
  refine ⟨R,V,rat.congr_pos (fun n ↦ ?_),?_⟩
  · simp only [Pi.add_apply,Pi.neg_apply,Pi.mul_apply,h.trace n,g.trace n]
    ring
  · rw [deg,show -(Q.natDegree:ℤ)*B.natDegree + (-P.natDegree:ℤ)*A.natDegree +
      -((-P.natDegree:ℤ)*B.natDegree) + -((-Q.natDegree:ℤ)*A.natDegree)=
      -(((P.natDegree:ℤ)-Q.natDegree)*((A.natDegree:ℤ)-B.natDegree)) by ring,
      Int.natAbs_neg,Int.natAbs_mul]
    exact Nat.mul_le_mul e f

theorem PhaseEulerDegreeBound.prod {J : Type} (I : Finset J) (S : J → ℕ → ℂ) (b : J → ℕ)
    (bounds : ∀ i∈I,PhaseEulerDegreeBound (S i) (b i)) :
    PhaseEulerDegreeBound (∏ i∈I,S i) (∏ i∈I,b i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨1,pointFactor 1,linearDenominator 1 1 (by simp),by rw [pointFactor_degree 1 one_ne_zero]; simp⟩
  | insert i I hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (bounds i (mem_insert_self ..)).mul (ih (fun j hj ↦ bounds j (mem_insert_of_mem hj)))

end DimensionGrowth.BettiPhaseGraph
