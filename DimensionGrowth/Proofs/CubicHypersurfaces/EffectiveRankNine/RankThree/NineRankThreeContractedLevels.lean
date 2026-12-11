/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres

/-! On every unfactored ternary net, the full compatible affine level
has at most eight times the residue cardinality points. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricRadical_unfactoredLevel_card {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    {N : ℕ} (M : Mat k N) (sym : M.IsSymm) (two : M.rank+2≤N) (B : Fin N → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (essential : quadricZeroCentreTangentEssential M B)
    (unfactored : ∀ L : Poly k 3, L.IsHomogeneous 1 → L≠0 →
      ∃ Q∈(quadricRadicalOutputMap M B).range, ¬L ∣ Q)
    (d v : Vec k N) (p : Vec k 3) (u r : k) (den : u+r≠0) :
    (Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p u r∈M.mulVecLin.range).card
      ≤8*Fintype.card k := by
  let S := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p u r∈M.mulVecLin.range
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with empty | hit
  · simp [empty]
  obtain ⟨w,cap,_⟩ := quadricRegularRadical_levelCard M sym B bh d v p u r den hit
  let V := (quadricRadicalOutputMap M B).range
  have dim : finrank k V+M.rank=N := quadricRadicalOutput_finrank M B essential
  have qhom := quadricRadicalOutput_homogeneous M B bh
  by_cases live : ∃ Q∈V, eval w Q≠0
  · exact cap.trans (ternaryQuadratic_nonzeroLevel_card V (by omega) qhom w live).1
  · push Not at live
    have zero : {x : Vec k 3 | ∀ Q∈V, eval x Q=eval w Q}={x : Vec k 3 | ∀ Q∈V, eval x Q=0} := by
      ext x
      exact ⟨fun h Q hQ ↦ (h Q hQ).trans (live Q hQ),fun h Q hQ ↦ (h Q hQ).trans (live Q hQ).symm⟩
    have bound : S.card ≤ {x : Vec k 3 | ∀ Q∈V, eval x Q=0}.ncard := zero ▸ cap
    obtain ⟨finite,four⟩ := ternaryQuadrics_regularBase V (by omega) qhom unfactored
    have small := bound.trans (ternaryQuadratic_zeroLevel_card V qhom finite four)
    have q := Fintype.card_pos (α:=k)
    omega

end DimensionGrowth
