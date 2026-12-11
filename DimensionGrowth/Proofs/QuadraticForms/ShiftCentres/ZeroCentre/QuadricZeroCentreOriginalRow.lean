/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeRow
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreNormalChange

/-! The nonzero-output, zero-centre contribution in the project's
original scalarPiece transform. The endpoint open may be any residue
set in the three normal coordinates. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

def quadricZeroCentreScalarPieceOn (F : Poly k (N+3)) (P : k → Prop)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (d v : Vec k N) (p l : Vec k 3) : ℂ :=
  scalarPiece ψ F {a | back a ∈ O}
    (fun _ a b r ↦ (b*r*(b+r)≠0 ∧ P (b*r/(b+r))) ∧
      (back a+(r/(b+r)) • p) 0=0)
    (Fin.append d p) (Fin.append v l)

def quadricZeroCentreScalarPiece (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (d v : Vec k N) (p l : Vec k 3) : ℂ :=
  quadricZeroCentreScalarPieceOn F (fun U ↦ v+U • quadricZeroCentreShift M B d p≠0) O ψ d v p l

open scoped Classical in
theorem quadricZeroCentre_scalarPiece_reindexOn (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (C₀ : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C₀ x t)
    (P : k → Prop) [DecidablePred P] (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (d v : Vec k N) (p l : Vec k 3) :
    quadricZeroCentreScalarPieceOn F P O ψ d v p l =
      ∑ U ∈ Finset.univ.filter (fun U : k ↦ U≠0 ∧ P U),
        quadricZeroCentreFixedUSum M B C₀ d v p l ψ U (quadricZeroCentreEndpointMask O p) := by
  classical
  let h := Fin.append d p
  let freq := Fin.append v l
  let mask := {a : Vec k (N+3) | back a ∈ O}
  let good (b r : k) := b*r*(b+r) ≠ 0 ∧ P (b*r/(b+r))
  let g (b r : k) (a : Vec k (N+3)) := b*eval a F+r*eval (a+h) F+dot freq a
  let f (b r : k) := phaseSum ψ {a : Vec k (N+3) | back a∈O ∧ back a+p∈O ∧
    (back a+(r/(b+r)) • p) 0=0} (g b r)
  have ends (a : Vec k (N+3)) : appendMask mask h a ↔ back a∈O ∧ back a+p∈O := by
    have eq : back (a+h)=back a+p := funext fun j ↦ by simp [h,back,-Fin.natAdd_eq_addNat]
    change _ ∧ back (a+h)∈O ↔ _
    rw [eq]
    rfl
  have one (b r : k) : phaseSum ψ {a : Vec k (N+3) | appendMask mask h a ∧ good b r ∧ (back a+(r/(b+r)) • p) 0=0}
      (g b r) = if good b r then f b r else 0 := by
    by_cases ok : good b r
    · rw [ite_eq_left ok]
      apply congrArg (fun S ↦ phaseSum ψ S (g b r))
      ext a
      simp only [Set.mem_ofPred_eq,ends,ok,true_and,and_assoc]
    · simp [phaseSum,ok]
  change (Fintype.card k:ℂ)⁻¹^2*
    (∑ b : k, ∑ r : k, phaseSum ψ {a : Vec k (N+3) | appendMask mask h a ∧ good b r ∧
      (back a+(r/(b+r)) • p) 0=0} (g b r))=_
  simp_rw [one]
  rw [quadricZeroCentre_scalarChangeOn P f,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hu
  obtain ⟨nu,_⟩ := (Finset.mem_filter.mp hu).2
  rw [quadricZeroCentreFixedUSum,inv_pow]
  apply congrArg (fun z : ℂ ↦ ((Fintype.card k : ℂ)^2)⁻¹ * z)
  apply Finset.sum_congr rfl
  intro ρ hr
  obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hr).2
  obtain ⟨_,_,ratio⟩ := quadricZeroCentre_scalar_inverse U ρ nu n0 n1
  dsimp only [f]
  rw [ratio]
  exact quadricZeroCentre_original_phaseSlice F M B C₀ model O d v p l ψ U ρ

open scoped Classical in
theorem quadricZeroCentre_scalarPiece_reindex (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (C₀ : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C₀ x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (d v : Vec k N) (p l : Vec k 3) :
    quadricZeroCentreScalarPiece F M B O ψ d v p l =
      ∑ U ∈ Finset.univ.filter (fun U : k ↦ U≠0 ∧ v+U • quadricZeroCentreShift M B d p≠0),
        quadricZeroCentreFixedUSum M B C₀ d v p l ψ U (quadricZeroCentreEndpointMask O p) :=
  quadricZeroCentre_scalarPiece_reindexOn F M B C₀ model (fun U : k ↦ v+U • quadricZeroCentreShift M B d p≠0) O ψ d v p l

open scoped Classical in
/-- The original correlation piece with its two scalar normalizations,
both endpoint restrictions, zero centre and nonzero output satisfies
the fifth-scale budget in every split frame with N at least seven. -/
theorem quadricZeroCentre_original_nonzero_fitsFifth (N : ℕ) (large : 7 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3 < Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C₀ : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C₀ d p) →
      ∀ (O : Set (Vec k 3)) (ψ : AddChar k ℂ), ψ≠1 →
      fitsFifth (fun x : Vec k ((N+3)+(N+3)) ↦
        let h : Vec k (N+3) := front x
        let freq : Vec k (N+3) := back x
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPiece F M B O ψ (front h) (front freq) p (back freq)) 4 b := by
  classical
  obtain ⟨b,bound⟩ := quadricZeroCentre_split_nonzero_fitsFifth N large
  refine ⟨b,?_⟩
  intro k _ _ _ q F hom full M sym B quad rank C₀ model O ψ nontriv
  let keep (x : Vec k ((N+3)+(N+3))) (_u : k) := quadricZeroCentreEndpointMask O (back (front (n:=N+3) x))
  refine (congrArg (fun G : Vec k ((N+3)+(N+3)) → ℂ ↦ fitsFifth G 4 b) ?_).mpr
    (bound k q F hom full M sym B quad rank C₀ model ψ nontriv keep)
  funext x
  let h : Vec k (N+3) := front x
  let freq : Vec k (N+3) := back x
  have sameL : back (m:=(N+3)+N) (n:=3) x = back (m:=N) freq :=
    funext fun i ↦ congrArg x (Fin.ext (Nat.add_assoc (N+3) N i))
  simp only [quadricZeroCentreNonzeroPart,sameL,keep]
  change (if (back (m:=N) (n:=3) h) 0=0 then _ else _) =
    (if (back (m:=N) (n:=3) h) 0=0 then _ else _)
  by_cases zero : (back (m:=N) (n:=3) h) 0=0
  · rw [ite_eq_left zero,ite_eq_left zero]
  · rw [ite_eq_right zero,ite_eq_right zero]
    exact quadricZeroCentre_scalarPiece_reindex F M B C₀ model O ψ (front h) (front freq) (back h) (back freq)

end DimensionGrowth
