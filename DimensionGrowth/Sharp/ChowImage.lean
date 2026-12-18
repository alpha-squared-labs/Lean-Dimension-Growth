/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowCover
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}

def sweep (F P : Poly k 4) (e : Fin (r+1) ≃ ConicTestGrid)
    (I : Ideal (Poly k (r+1))) :=
  {x | ∃ u ∈ zeroLocus k I, Incident F P e u x}

theorem sweepConstructible (I : Ideal (Poly k (r+1))) {b : ℕ} (c : complexity (diagram F P e) b) :
    ∃ a, complexity (sweep F P e I) a := by
  obtain ⟨s,hs⟩ := I.fg_of_isNoetherianRing
  let V : Chart k (r+1) := ⟨s.toList,[]⟩
  let U := V.pullCoordinates (Fin.castAdd 4)
  have on (z : Vec k ((r+1)+4)) : z ∈ U.carrier ↔ firstPart z ∈ zeroLocus k I := by
    rw [Chart.pullCoordinates_mem,← hs,zeroLocus_span]
    simp [V,Chart.carrier,aeval_eq_eval,Function.comp_def]
    rfl
  obtain ⟨_,h⟩ := U.exists_bound
  have bound := c.inter (Chart.complexity_carrier h)
  have eq : sweep F P e I = (fun z : Vec k ((r+1)+4) ↦ z ∘ Fin.natAdd (r+1)) ''
      (diagram F P e ∩ U.carrier) := by
    ext x
    constructor
    · rintro ⟨u,hu,inc⟩
      exact ⟨Fin.append u x,⟨(diagram_append _ _).mpr inc,(on _).mpr (by simpa)⟩,sndBlock u x⟩
    rintro ⟨z,⟨hz,mem⟩,rfl⟩
    exact ⟨_,(on z).mp mem,hz⟩
  rw [eq]
  exact (constructibleCoordinateImage_bound _ _ _ (Fin.natAdd (r+1))).imp (fun _ f ↦ f k _ bound)

theorem openOfDense {I : Ideal (Poly k n)} (pr : I.IsPrime) {W : Set (Vec k n)}
    (dense : vanishingIdeal k W ≤ I) {b : ℕ} (c : complexity W b) :
    ∃ G : Poly k n, (∃ x ∈ W, eval x G ≠ 0) ∧ ∀ x ∈ zeroLocus k I, eval x G ≠ 0 → x ∈ W := by
  obtain ⟨_,l,_,_,eq⟩ := c
  obtain ⟨i,le⟩ := primePiece pr dense (G:=1) pr.one_notMem
    (fun i : Fin l.length ↦ (l.get i).carrier) (by
      intro z hz _
      rw [eq] at hz
      obtain ⟨U,hu,m⟩ := hz
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hu
      exact ⟨i,m⟩)
  let U := l.get i
  have has : (W ∩ U.carrier).Nonempty := by
    by_contra! h
    exact pr.one_notMem (le (by rw [h,vanishingIdeal_empty]; exact Submodule.mem_top))
  obtain ⟨x,hx,h⟩ := has
  let G := ∏ p ∈ U.inequations.toFinset, p
  have ne (z : Vec k n) : eval z G ≠ 0 ↔ ∀ p ∈ U.inequations, eval z p ≠ 0 := by
    simp [G,Finset.prod_ne_zero_iff]
  refine ⟨G,⟨x,hx,(ne x).mpr h.2⟩,?_⟩
  intro z hz nz
  rw [eq]
  exact ⟨U,l.get_mem i,fun p hp ↦ hz p (le (fun _ hw ↦ hw.2.1 p hp)),(ne _).mp nz⟩

end DimensionGrowth.SharpTest

