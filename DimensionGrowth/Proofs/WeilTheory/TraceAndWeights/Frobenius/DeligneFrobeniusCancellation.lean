/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.DeligneFrobeniusExactSpectra

/-! Cancellation of Frobenius spectra across adjacent cohomological degrees.
It preserves alternating power traces over every finite extension and puts each
remaining eigenvalue in the spectrum of a piece of the same degree. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.Deligne

/-- An open-closed localization removes the spectra of its connecting images
from consecutive terms. The endpoints mark the range of the trace formula. -/
structure FrobeniusCancellation (N : ℕ) (pieces whole : ℕ → Multiset ℂ) where
  boundary : ℕ → Multiset ℂ
  balance : ∀ i, pieces i = whole i + boundary i + boundary (i+1)
  first : boundary 0 = 0
  last : boundary N = 0

namespace FrobeniusCancellation
variable {N : ℕ} {P Q R S : ℕ → Multiset ℂ}

def refl (P : ℕ → Multiset ℂ) : FrobeniusCancellation N P P where
  boundary _ := 0
  balance _ := by simp
  first := rfl
  last := rfl

/-- Successive excisions add the actual image spectra of the connecting maps. -/
def trans (a : FrobeniusCancellation N P Q) (b : FrobeniusCancellation N Q R) : FrobeniusCancellation N P R where
  boundary i := a.boundary i + b.boundary i
  balance i := by rw [a.balance i,b.balance i]; ac_rfl
  first := by rw [a.first,b.first,add_zero]
  last := by rw [a.last,b.last,add_zero]

def add (a : FrobeniusCancellation N P Q) (b : FrobeniusCancellation N R S) :
    FrobeniusCancellation N (fun i ↦ P i + R i) (fun i ↦ Q i + S i) where
  boundary i := a.boundary i + b.boundary i
  balance i := by rw [a.balance i,b.balance i]; ac_rfl
  first := by rw [a.first,b.first,add_zero]
  last := by rw [a.last,b.last,add_zero]

theorem mem_pieces (a : FrobeniusCancellation N P Q) {i : ℕ} {α : ℂ} (h : α ∈ Q i) : α ∈ P i := by
  rw [a.balance]
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h)))

theorem whole_zero (a : FrobeniusCancellation N P Q) {i : ℕ} (zero : P i = 0) : Q i = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro α h
  simpa only [zero,Multiset.notMem_zero] using a.mem_pieces h

private theorem alternating_boundary_sum (B : ℕ → ℂ) (d : ℕ) :
    (∑ i ∈ Finset.range d, (-1 : ℂ)^i * (B i + B (i+1))) = B 0 - (-1 : ℂ)^d * B d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

/-- Every positive power trace, and also the zeroth one, is preserved after the
adjacent image spectra are removed. The finite truncation has both endpoints. -/
theorem alternating_powers (a : FrobeniusCancellation N P Q) (d : ℕ) :
    (∑ i ∈ Finset.range N, (-1 : ℂ)^i * ((P i).map (·^d)).sum) =
      ∑ i ∈ Finset.range N, (-1 : ℂ)^i * ((Q i).map (·^d)).sum := by
  let tr : Multiset ℂ →+ ℂ := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ d))
  have row (i) : (-1 : ℂ)^i * tr (P i) =
      (-1 : ℂ)^i * tr (Q i) + (-1 : ℂ)^i * (tr (a.boundary i) + tr (a.boundary (i+1))) := by
    rw [a.balance i,map_add,map_add,add_assoc,mul_add]
  change (∑ i ∈ Finset.range N, (-1 : ℂ)^i * tr (P i)) = _
  simp_rw [row]
  rw [Finset.sum_add_distrib,alternating_boundary_sum (fun i ↦ tr (a.boundary i)) N]
  simp only [a.first,a.last,map_zero,mul_zero,sub_zero,add_zero]
  rfl

/-- Excision in the reverse direction computes the character sum of an open
from the ambient and closed power traces at the same extension degree. -/
theorem open_alternating_powers (a : FrobeniusCancellation N (fun i ↦ P i + Q i) R) (d : ℕ) :
    (∑ i ∈ Finset.range N, (-1 : ℂ)^i * ((P i).map (·^d)).sum) =
      (∑ i ∈ Finset.range N, (-1 : ℂ)^i * ((R i).map (·^d)).sum) -
      ∑ i ∈ Finset.range N, (-1 : ℂ)^i * ((Q i).map (·^d)).sum := by
  apply eq_sub_iff_add_eq.mpr
  simpa only [Multiset.map_add,Multiset.sum_add,mul_add,Finset.sum_add_distrib] using a.alternating_powers d

/-- A segment of a genuine long exact sequence supplies the whole cancellation
certificate, including the incoming degree preceding zero. Here Z(i+1) denotes
the closed term in degree i, and the map Z(i) → U(i) is its incoming boundary. -/
def ofExact (U X Z : ℕ → FrobeniusModule)
    (δ : ∀ i, (Z i).Map (U i)) (f : ∀ i, (U i).Map (X i)) (g : ∀ i, (X i).Map (Z (i+1)))
    (left : ∀ i, (δ i).hom.range = (f i).hom.ker) (middle : ∀ i, (f i).hom.range = (g i).hom.ker)
    (right : ∀ i, (g i).hom.range = (δ (i+1)).hom.ker)
    (first : (δ 0).imageSpectrum = 0) (last : (δ N).imageSpectrum = 0) :
    FrobeniusCancellation N (fun i ↦ (U i).spectrum + (Z (i+1)).spectrum) (fun i ↦ (X i).spectrum) where
  boundary i := (δ i).imageSpectrum
  balance i := FrobeniusModule.localization_spectra (δ i) (f i) (g i) (δ (i+1)) (left i) (middle i) (right i)
  first := first
  last := last

end FrobeniusCancellation
end DimensionGrowth.Deligne
