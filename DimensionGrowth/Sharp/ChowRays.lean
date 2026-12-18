/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FourRoots
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}
variable {A : Poly k (4+4)} {G H : Poly k 4} {x y : Vec k 4}
variable {u v : Vec k 4}

theorem projectiveScale {I : Ideal (Poly k n)} (pr : IsProjectiveIdeal I) {w : Vec k n}
    (hw : w ∈ zeroLocus k I) (c : k) : c • w ∈ zeroLocus k I := by
  intro p hp
  change eval _ p = 0
  by_contra ne
  obtain ⟨i,_,h⟩ := pieceAt ne
  have d : (homogeneousComponent i p).IsHomogeneous i := homogeneousComponent_mem i p
  have z : eval w (homogeneousComponent i p) = 0 := hw _ (pr.1 p hp i)
  exact h (by rw [d.eval_smul,z,mul_zero])

def rays (I : Ideal (Poly k n)) :=
  {U : Submodule k (Vec k n) | finrank k U = 1 ∧ I ≤ vanishingIdeal k (U : Set (Vec k n))}

theorem rayOf {I : Ideal (Poly k n)} (pr : IsProjectiveIdeal I) {w : Vec k n}
    (hw : w ∈ zeroLocus k I) (nz : w ≠ 0) : Submodule.span k {w} ∈ rays I := by
  refine ⟨finrank_span_singleton nz,?_⟩
  intro p hp z hz
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact projectiveScale pr hw c p hp

theorem cutRay {I : Ideal (Poly k n)} (pr : IsProjectiveIdeal I) {w : Vec k n}
    (hw : w ∈ zeroLocus k I) (nz : w ≠ 0) {a : Vec k n} (z : a ⬝ᵥ w = 0) :
    Submodule.span k {w} ∈ rays (I ⊔ Ideal.span {linForm a}) := by
  have h := rayOf pr hw nz
  refine ⟨h.1,sup_le h.2 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))⟩
  intro t ht
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
  change eval _ _ = 0
  rw [evLin,dotProduct_smul,z,smul_zero]

theorem PlaneCurve.linePolynomial (C : PlaneCurve k) (e : Fin (r+1) ≃ ConicTestGrid) :
    ∃ L : Poly k (4+4), L ≠ 0 ∧ ∀ s t : Vec k 4,
      eval (Fin.append s t) L = eval (pluckerSix s t) C.form := by
  have a : Coords 1 (fun z : Vec k (4+4) ↦ (firstPart z : Vec k 4)) := Coords.self.fst
  have b : Coords 1 (fun z : Vec k (4+4) ↦ (lastPart z : Vec k 4)) := Coords.self.snd
  obtain ⟨L,_,h⟩ := Deg.test C.hom.totalDegree_le
    ((b.scale (a.dot C.y)).sub (a.scale (b.dot C.y)))
  have eq (s t : Vec k 4) : eval (Fin.append s t) L = eval (pluckerSix s t) C.form := by
    simp only [C.value,h,fstBlock,sndBlock]
    rfl
  refine ⟨L,fun z ↦ C.gridNZ e ?_,eq⟩
  funext j
  exact (eq (quadraticGridPoint (e j).1) (quadraticGridPoint (e j).2)).symm.trans (by rw [z,map_zero];rfl)

theorem PlaneCurve.sameRay (C D : PlaneCurve k) (e : Fin (r+1) ≃ ConicTestGrid)
    (eq : Submodule.span k {C.grid e} = Submodule.span k {D.grid e}) : C.pts = D.pts := by
  obtain ⟨b,h⟩ := Submodule.mem_span_singleton.mp
    (show C.grid e ∈ Submodule.span k {D.grid e} by rw [←eq]; exact Submodule.subset_span (by simp))
  exact C.gridRecover D (c:=b) (fun z ↦ C.gridNZ e (by rw [←h,z,zero_smul])) h.symm

end DimensionGrowth.SharpTest

