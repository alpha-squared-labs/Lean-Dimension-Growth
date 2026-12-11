/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroOutputSupport
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroOutputBound
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreOriginalRow
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The zero-output part of the original correlation on the two y-open
endpoints. A projective base direction is allowed when the original
cubic restricts nontrivially to it. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

open scoped Classical in
def quadricZeroOutputScalarPiece (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (ψ : AddChar k ℂ) (x : Vec k ((N+3)+(N+3))) : ℂ :=
  let h : Vec k (N+3) := front x
  let w : Vec k (N+3) := back x
  let d : Vec k N := front h
  let p : Vec k 3 := back h
  let v : Vec k N := front w
  if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun U ↦ v+U • quadricZeroCentreShift M B d p=0)
    {t : Vec k 3 | t 0 ≠ 0} ψ d v p (back w)

/-- Fifth-scale estimate over the entire original shift and frequency
space. For a fixed zero-output scalar the row is (N-1/2,N-1), for a
nontrivial family it is (N+1/2,2N-3). This includes the extremal N=7. -/
theorem quadricZeroOutput_original_fitsFifth (N : ℕ) (large : 7 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3 < Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      quadricZeroOutputCubicNonzero F B →
      ∀ (C : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 3 b := by
  classical
  let m := (N+3)+N
  let r : ℝ × ℕ := ((N:ℝ)-1/2,N-1)
  let t : ℝ × ℕ := ((N:ℝ)+1/2,2*N-3)
  have num : (7:ℝ) ≤ N := by exact_mod_cast large
  obtain ⟨b₁,ordinary⟩ := quadricZeroOutput_jointSupport N (by omega)
  let b := max b₁ (m+(m+1)+1)
  obtain ⟨L,rows⟩ := quadricZeroCentre_admissibleTwoRows N b r t 3 (by norm_num) (by dsimp [r]; omega)
    (by dsimp [r,t]; omega) (by push_cast; linarith)
    (by dsimp [r]; push_cast [Nat.cast_sub (by omega : 1≤N)]; linarith)
    (by dsimp [t]; push_cast [Nat.cast_sub (by omega : 3≤2*N)]; linarith)
  refine ⟨L,?_⟩
  intro k _ _ _ q F cubic full M sym B hom rank good C model ψ nontriv
  obtain ⟨S,cs,ds,hitS⟩ := ordinary k M B hom
  have essential := quadricZeroCentre_tangentEssential_of_effective q F cubic full M sym B C model
  obtain ⟨T,ct,dt,hitT⟩ := quadricZeroOutput_multipleSupport M sym B hom essential
  let G := quadricZeroOutputScalarPiece F M B ψ
  let Q := residueSize k
  have pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have bounds (x : Vec k ((N+3)+(N+3))) :
      ‖G x‖ ≤ 3*Q^t.1 ∧ (¬geomGrid T (front (m:=m) (n:=3) x) → ‖G x‖ ≤ 3*Q^r.1) ∧
        (¬geomGrid S (front (m:=m) (n:=3) x) → G x=0) := by
    let h : Vec k (N+3) := front x
    let w : Vec k (N+3) := back x
    let d : Vec k N := front h
    let p : Vec k 3 := back h
    let v : Vec k N := front w
    let l : Vec k 3 := back w
    let D := quadricZeroCentreShift M B d p
    let P (u : k) := v+u • D=0
    let V := Finset.univ.filter (fun u : k ↦ u ≠ 0 ∧ P u)
    let O := {t : Vec k 3 | t 0 ≠ 0}
    let f (u : k) := quadricZeroCentreFixedUSum M B C d v p l ψ u (quadricZeroCentreEndpointMask O p)
    have coords : Fin.append (Fin.append d p) v=front (m:=m) (n:=3) x := by
      rw [show Fin.append d p=h from Fin.append_castAdd_natAdd]
      exact @Fin.append_castAdd_natAdd (N+3) N k (front (m:=m) (n:=3) x)
    by_cases zero : p 0=0
    · have vanish : G x=0 := ite_eq_left zero
      exact ⟨by rw [vanish,norm_zero]; positivity,fun _ ↦ by rw [vanish,norm_zero]; positivity,fun _ ↦ vanish⟩
    have val : G x=∑ u ∈ V, f u := (ite_eq_right zero).trans
      (quadricZeroCentre_scalarPiece_reindexOn F M B C model P O ψ d v p l)
    rw [val]
    have each (u : k) (hu : u ∈ V) : ‖f u‖ ≤ 3*Q^r.1 := by
      obtain ⟨unit,eq⟩ := (Finset.mem_filter.mp hu).2
      exact quadricZeroOutput_fixedU_bound F cubic M sym B hom C model rank good d v p l zero ψ nontriv u unit eq
    refine ⟨?_,?_,?_⟩
    · calc
        _ ≤ ∑ u ∈ V, ‖f u‖ := norm_sum_le ..
        _ ≤ ∑ _u ∈ V, 3*Q^r.1 := Finset.sum_le_sum each
        _ = V.card*(3*Q^r.1) := by simp
        _ ≤ Q*(3*Q^r.1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          change (V.card:ℝ) ≤ (Fintype.card k:ℝ)
          exact_mod_cast Finset.card_le_univ V
        _ = 3*Q^t.1 := by
          rw [mul_left_comm,mul_comm Q (Q^r.1),←Real.rpow_add_one pos.ne']
          dsimp [r,t]
          congr 2
          ring
    · intro away
      rcases V.eq_empty_or_nonempty with e | ⟨u,hu⟩
      · rw [e,Finset.sum_empty,norm_zero]; positivity
      rw [Finset.sum_eq_single_of_mem u hu]
      · exact each _ hu
      · intro u' hu' ne
        exact (away (coords ▸ hitT d v p zero u' u ne (Finset.mem_filter.mp hu').2.2
          (Finset.mem_filter.mp hu).2.2)).elim
    · intro away
      exact Finset.sum_eq_zero fun u hu ↦ (away (coords ▸ hitS d v p u (Finset.mem_filter.mp hu).2.2)).elim
  exact rows k S T G (cs.enlarge (le_max_left ..)) ds (ct.enlarge (le_max_right ..)) dt
    (fun x ↦ (bounds x).1) (fun x ↦ (bounds x).2.1) (fun x ↦ (bounds x).2.2)

end DimensionGrowth
