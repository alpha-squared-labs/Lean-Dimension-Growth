/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreStrata
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The entire nonzero-output, zero-centre part of the nonopposite
transform in a split frame, including all compatible scalars and all
normal frequencies. The two nonzero rows satisfy the fifth-scale test
as soon as N is at least seven. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

def quadricZeroCentreNonzeroPart (M : Mat k N) (B : Fin N → Poly k 3) (C₀ : Vec k 3 → k)
    (ψ : AddChar k ℂ) (mask : Vec k ((N+3)+(N+3)) → k → k → Vec k 2 → Prop)
    (x : Vec k ((N+3)+(N+3))) : ℂ := by
  classical
  let w : Vec k ((N+3)+N) := front (n:=3) x
  let h : Vec k (N+3) := front w
  let d : Vec k N := front h
  let p : Vec k 3 := back h
  let v : Vec k N := back w
  let l : Vec k 3 := back x
  let V := Finset.univ.filter fun U : k ↦ U ≠ 0 ∧ v+U • quadricZeroCentreShift M B d p ≠ 0
  exact if p 0=0 then 0 else ∑ U ∈ V, quadricZeroCentreFixedUSum M B C₀ d v p l ψ U (mask x U)

private theorem weakenZeroCentreCodimension {L : Type} [Field L] {m j i : ℕ}
    {T : Set (Vec L m)} (cod : codimAtLeast T i) (le : j ≤ i) : codimAtLeast T j := by
  rcases cod with empty | ⟨size,dim⟩
  · exact Or.inl empty
  · exact Or.inr ⟨le.trans size,dim.trans (by exact_mod_cast Nat.sub_le_sub_left le m)⟩

/-- The supplied cubic is essential and agrees with the split model on
the residue field itself. No rank assumption on its symmetric tangential
matrix, no restriction on the transverse radical rank, and no bound on
the number of compatible U's is needed for this part. -/
theorem quadricZeroCentre_split_nonzero_fitsFifth (N : ℕ) (large : 7 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3 < Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C₀ : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C₀ d p) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ mask, fitsFifth (quadricZeroCentreNonzeroPart M B C₀ ψ mask) 4 b := by
  classical
  obtain ⟨a,small⟩ := quadricZeroCentre_split_nonzeroRow N (by omega)
  let m := (N+3)+N
  let b := max a (m+(m+1)+1)
  obtain ⟨b',table⟩ := quadricZeroCentre_twoRows_fitsFifth N b large
  refine ⟨b',?_⟩
  intro k _ _ _ q F cubic full M sym B hom rank C₀ model ψ nontriv mask
  obtain ⟨S,cS,dS,finite⟩ := small k M B sym hom rank
  have essential := quadricZeroCentre_tangentEssential_of_effective q F cubic full M sym B C₀ model
  obtain ⟨W,T,dim,inside,cT,dT,classify⟩ := quadricZeroCentre_freeScalar_support M sym B hom essential
  let G := quadricZeroCentreNonzeroPart M B C₀ ψ mask
  have bounds (x : Vec k ((N+3)+(N+3))) :
      ‖G x‖ ≤ 4*(Fintype.card k:ℝ)^N ∧
        (¬geomGrid T (front (m := m) (n := 3) x) → ‖G x‖ ≤ 4*(Fintype.card k:ℝ)^(N-1)) ∧
        (¬geomGrid S (front (m := m) (n := 3) x) → G x=0) := by
    let w : Vec k ((N+3)+N) := front (n:=3) x
    let h : Vec k (N+3) := front w
    let d : Vec k N := front h
    let p : Vec k 3 := back h
    let v : Vec k N := back w
    let l : Vec k 3 := back x
    let V := Finset.univ.filter fun U : k ↦ U ≠ 0 ∧ v+U • quadricZeroCentreShift M B d p ≠ 0
    have nonzero (U) (mem : U ∈ V) := (Finset.mem_filter.mp mem).2
    have coordinates : Fin.append (Fin.append d p) v=w := by
      rw [show Fin.append d p=h from Fin.append_castAdd_natAdd]
      exact Fin.append_castAdd_natAdd
    by_cases zero : p 0=0
    · have vanish : G x=0 := ite_eq_left zero
      exact ⟨by rw [vanish,norm_zero]; positivity,fun _ ↦ by rw [vanish,norm_zero]; positivity,fun _ ↦ vanish⟩
    have value : G x=∑ U ∈ V, quadricZeroCentreFixedUSum M B C₀ d v p l ψ U (mask x U) := ite_eq_right zero
    rw [value]
    obtain ⟨cap,support⟩ := finite C₀ d v p l ψ nontriv V nonzero (mask x)
    have ne : ¬(v ∈ W ∧ quadricZeroCentreShift M B d p ∈ W) → _ :=
      quadricZeroCentre_scalarFamily_off_output (by omega) M sym B hom rank C₀ d v p l ψ nontriv V nonzero (mask x) W inside
    refine ⟨cap.trans ?_,fun away ↦ ne (fun both ↦ away (show geomGrid T w by rw [←coordinates]; exact (classify d p v zero).mpr both)),
      fun away ↦ support (fun hit ↦ away (show geomGrid S w by rw [←coordinates]; exact hit))⟩
    calc
      _ ≤ (Fintype.card k:ℝ)*(4*(Fintype.card k:ℝ)^(N-1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ V) (by positivity)
      _ = _ := by
        rw [show (Fintype.card k:ℝ)^N=(Fintype.card k:ℝ)^(N-1)*(Fintype.card k:ℝ) from
          by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤N)]]
        ring
  exact table k S T G (cS.enlarge (le_max_left ..)) dS (cT.enlarge (le_max_right ..))
    (weakenZeroCentreCodimension dT (by omega)) (fun x ↦ (bounds x).1)
    (fun x ↦ (bounds x).2.1) (fun x ↦ (bounds x).2.2)

end DimensionGrowth
