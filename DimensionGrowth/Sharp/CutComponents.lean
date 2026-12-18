/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicWitness
public import DimensionGrowth.Sharp.LinearDivisors
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}

theorem pieceAt (nz : eval x P ≠ 0) :
    ∃ i ≤ P.totalDegree, eval x (homogeneousComponent i P) ≠ 0 := by
  by_contra! all
  apply nz
  have e := congrArg (eval x) (sum_homogeneousComponent P)
  rw [map_sum] at e
  exact e.symm.trans (Finset.sum_eq_zero fun i hi ↦ all i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem pieceVanish [Infinite k] (van : ∀ t : k, eval (t • x) P = 0) (i : ℕ) :
    eval x (homogeneousComponent i P) = 0 := by
  have z : linePoly P 0 x = 0 :=
    Polynomial.funext fun t ↦ by rw [atLine,zero_add,van,Polynomial.eval_zero]
  rw [←coeff_aeval_C_mul_X]
  simpa only [linePoly,Pi.zero_apply,map_zero,zero_add,Polynomial.coeff_zero] using
    congrArg (fun p : Polynomial k ↦ p.coeff i) z

def lineCut {k : Type} [Field k] (F P : Poly k 4) :=
  {U : Submodule k (Vec k 4) | finrank k U = 2 ∧ ∀ x ∈ U, eval x F = 0 ∧ eval x P = 0}

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticSectionComponents : Prop :=
  ∀ {k : Type} [Field k] [Infinite k] {F P : Poly k 4} {x : Vec k 4},
    F.IsHomogeneous 4 → Irreducible F → eval x F = 0 → eval x P ≠ 0 →
    (lineCut F P).Finite ∧ (lineCut F P).ncard ≤ 4*P.totalDegree

theorem Result.quarticSectionComponents : Claim.quarticSectionComponents := by
  intro k _ _ F P x hom irr on nz
  obtain ⟨j,hj,hit⟩ := pieceAt nz
  let Q := homogeneousComponent j P
  have hq : Q.IsHomogeneous j := homogeneousComponent_mem _ _
  have vis (U) (hu : U ∈ lineCut F P) (v) (hv : v ∈ U) : eval v Q = 0 :=
    pieceVanish (fun t ↦ (hu.2 _ (U.smul_mem t hv)).2) j
  by_cases dz : j = 0
  · have empty : lineCut F P = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro U hu
      apply hit
      have e := hq.eval_smul (0:k) x
      rw [zero_smul,dz,pow_zero,one_mul,vis _ hu _ U.zero_mem] at e
      exact e.symm
    simp [empty]
  let I := Ideal.span {F}
  have proper : Q ∉ I := by
    intro h
    obtain ⟨R,e⟩ := Ideal.mem_span_singleton.mp h
    exact hit (show eval x Q = 0 by rw [e,map_mul,on,zero_mul])
  have deg := section_dimDegree (d:=1) I (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) hq proper (by omega)
  obtain ⟨fin,count⟩ := linearComponents_count (I ⊔ Ideal.span {Q}) deg
  have sub : lineCut F P ⊆ {U : Submodule k (Vec k 4) | finrank k U = 2 ∧
      I ⊔ Ideal.span {Q} ≤ vanishingIdeal k (U : Set (Vec k 4))} := by
    intro U hu
    exact ⟨hu.1,sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr fun v hv ↦ (hu.2 v hv).1))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (vis U hu)))⟩
  exact ⟨fin.subset sub,(Set.ncard_le_ncard sub fin).trans (count.trans (by nlinarith))⟩

end DimensionGrowth
