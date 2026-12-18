/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConeIdeal
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d r : ℕ}

def Family (F : Poly k 4) (S : Set (Vec k 4)) :=
  (∃ C : PlaneCurve k, C.pts = S) ∧ ∀ z ∈ S, eval z F = 0

def familyCut (F P : Poly k 4) :=
  {S : Set (Vec k 4) | Family F S ∧ ∀ z ∈ S, eval z P = 0}

theorem cardByFinite {α : Type} (S : Set α) (d : ℕ)
    (bound : ∀ T ⊆ S, T.Finite → T.ncard ≤ d) : S.Finite ∧ S.ncard ≤ d := by
  have fin : S.Finite := by
    by_contra bad
    obtain ⟨T,sub,ht,e⟩ := Set.Infinite.exists_subset_ncard_eq bad (d+1)
    have := bound T sub ht
    omega
  exact ⟨fin,bound S Set.Subset.rfl fin⟩

theorem componentBound {I : Ideal (Poly k 4)} (deg : DimDegree I 1 d)
    (S : Set (Set (Vec k 4))) (good : ∀ T ∈ S, ∃ C : PlaneCurve k, C.pts = T)
    (sub : ∀ T ∈ S, I ≤ vanishingIdeal k T) : S.Finite ∧ S.ncard ≤ d := by
  apply cardByFinite
  intro A incl fin
  let _ := fin.fintype
  choose C eq using fun i : A ↦ good i.val (incl i.property)
  choose e pos h using fun i : A ↦ (C i).degree
  let P (i : A) := vanishingIdeal k (C i).pts
  have inc (i j : A) (ne : i ≠ j) (le : P i ≤ P j) : False := by
    have sub' : (C j).pts ⊆ (C i).pts := by
      rw [←(C i).closed,←(C j).closed]
      exact zeroLocus_anti_mono le
    have equal := sameClosed (C i).prime (C j).closed sub'
      (d:=2) (by simpa using (C j).dim) (by simpa using (C i).dim)
    exact ne (Subtype.ext ((eq i).symm.trans (equal.trans (eq j))))
  have sum := componentDegree_sum_le I deg P
    (fun i ↦ by unfold P;rw [eq];exact sub _ (incl i.property)) (fun i ↦ (C i).projective) inc e h
  calc
    A.ncard = ∑ _ : A, (1:ℕ) := by simp
    _ ≤ ∑ i, e i := Finset.sum_le_sum fun i _ ↦ pos i
    _ ≤ d := sum

theorem familyCut_count {F P : Poly k 4} (hom : F.IsHomogeneous 4) (irr : Irreducible F)
    {x : Vec k 4} (on : eval x F = 0) (nz : eval x P ≠ 0) :
    (familyCut F P).Finite ∧ (familyCut F P).ncard ≤ 4*P.totalDegree := by
  obtain ⟨j,hj,hit⟩ := pieceAt nz
  let Q := homogeneousComponent j P
  have hq : Q.IsHomogeneous j := homogeneousComponent_mem _ _
  have vis (S) (hs : S ∈ familyCut F P) (v) (hv : v ∈ S) : eval v Q = 0 := by
    obtain ⟨⟨⟨C,rfl⟩,_⟩,van⟩ := hs
    exact pieceVanish (fun t ↦ van _ (C.smul t hv)) j
  by_cases dz : j = 0
  · have empty : familyCut F P = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨C,e⟩ := hs.1.1
      obtain ⟨z,hz,_⟩ := C.somePoint
      have mem : (0 : Vec k 4) ∈ S := by rw [←e];simpa using C.smul 0 hz
      apply hit
      have e' := hq.eval_smul (0:k) x
      rw [zero_smul,dz,pow_zero,one_mul,vis _ hs _ mem] at e'
      exact e'.symm
    simp [empty]
  let I := Ideal.span {F}
  have proper : Q ∉ I := by
    intro h
    obtain ⟨R,e⟩ := Ideal.mem_span_singleton.mp h
    exact hit (show eval x Q = 0 by rw [e,map_mul,on,zero_mul])
  have deg := section_dimDegree (d:=1) I (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) hq proper (by omega)
  obtain ⟨fin,cap⟩ := componentBound deg (familyCut F P) (fun _ h ↦ h.1.1)
    (fun _ h ↦ sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h.1.2))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (vis _ h))))
  exact ⟨fin,cap.trans (by nlinarith)⟩

end DimensionGrowth.SharpTest

