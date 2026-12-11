/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionGraph
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The coordinate ring of a regular hyperplane intersection is the
polynomial ring on the surviving variables, including the marked
coordinate. This also identifies the original phase restricted to the
intersection as an actual map on coordinate rings. -/
@[expose] public noncomputable section
open scoped Matrix BigOperators Classical
open MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
variable {k : Type} [Field k] {c d : ℕ} (A : Matrix (Fin c) (Fin c) k)
  (B : Matrix (Fin c) (Fin d) k) (b : Fin c → k)
local notation "P" => MvPolynomial (Fin c ⊕ Fin d) k

def equation (i : Fin c) : P :=
  (∑ j : Fin c, C (A i j) * X (.inl j)) + (∑ j : Fin d, C (B i j) * X (.inr j)) - C (b i)

def equations : Ideal (P) := Ideal.span (Set.range (equation A B b))

theorem satisfies_iff_equations (E : Type*) [CommRing E] [Algebra k E] (x : (Fin c ⊕ Fin d) → E) :
    satisfies A B b E x ↔ ∀ i, aeval x (equation A B b i) = 0 := by
  unfold satisfies
  rw [funext_iff]
  simp [equation, Matrix.mulVec, dotProduct, sub_eq_zero]

local notation "I" => equations A B b
local notation "ev" => aeval (Sum.elim (solved A B b) (X (R := k)))
local notation "q" => Ideal.Quotient.mkₐ k (I)

/-- The isomorphism from the coordinate ring of the original intersection
to the graph polynomial ring is substitution of the solved affine forms. -/
def coordinateRingEquiv (nz : A.det ≠ 0) : ((P) ⧸ (I)) ≃ₐ[k] Poly k d := by
  let x := Sum.elim (solved A B b) (X (R := k))
  have graph : satisfies A B b (Poly k d) x := (solved_iff _ _ _ _ nz _).mp (fun i ↦ by
    change solved A B b i = aeval X (solved A B b i)
    rw [aeval_X_left_apply])
  have van := (satisfies_iff_equations _ _ _ _ _).mp graph
  have kills : (I) ≤ RingHom.ker (ev).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact van i
  let φ := Ideal.Quotient.liftₐ (I) (ev) fun _ hp ↦ kills hp
  let v : (Fin c ⊕ Fin d) → ((P) ⧸ (I)) := fun i ↦ (q) (X i)
  let η : Poly k d →ₐ[k] ((P) ⧸ (I)) := aeval (v ∘ Sum.inr)
  have hq : aeval v = (q) := (aeval_unique (q)).symm
  have point : satisfies A B b ((P) ⧸ (I)) v := by
    apply (satisfies_iff_equations _ _ _ _ _).mpr
    intro i
    rw [hq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have eliminated := (solved_iff _ _ _ _ nz _).mpr point
  have comp : η.comp (ev) = (q) := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl j =>
      rw [AlgHom.comp_apply, aeval_X]
      exact (eliminated j).symm
    | inr j =>
      rw [AlgHom.comp_apply, aeval_X]
      exact aeval_X _ _
  refine AlgEquiv.ofAlgHom φ η ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro i
    change φ (aeval (v ∘ Sum.inr) (X i)) = X i
    rw [aeval_X]
    exact aeval_X _ _
  · apply AlgHom.ext
    intro y
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun comp f

theorem coordinateRingEquiv_mk (nz : A.det ≠ 0) (f : P) :
    coordinateRingEquiv A B b nz ((q) f) = (ev) f := rfl

@[simp] theorem coordinateRingEquiv_marked (nz : A.det ≠ 0) (j : Fin d) :
    coordinateRingEquiv A B b nz ((q) (X (.inr j))) = X j :=
  (coordinateRingEquiv_mk A B b nz _).trans (aeval_X _ _)

end DimensionGrowth.BettiPhaseGraph.GenericFlag
