/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! A net of ternary quadrics with no contracted ground line has uniform
nonzero fibres. Its finite projective base may be nonempty. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def noContractedRadicalLine {k : Type} [Field k] (V : Submodule k (Poly k 3)) : Prop :=
  ∀ W : Submodule k (Poly k 3),W≤V → 2≤finrank k W →
    ∀ L : Poly k 3,L.IsHomogeneous 1 → L≠0 → ∃ Q∈W,¬L∣Q

theorem quadricRadical_uncontractedLevels {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (ess : quadricZeroCentreTangentEssential M B) (rank : M.rank+3=N)
    (unc : noContractedRadicalLine (quadricRadicalOutputMap M B).range)
    (d v : Vec k N) (p : Vec k 3) (b r : k) (den : b+r≠0) :
    let S := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
    S.card≤8*Fintype.card k ∧ ((∃ c : M.mulVecLin.ker,c.val ⬝ᵥ v+b*r/(b+r)*eval p (quadricRadicalOutputMap M B c)≠0) → S.card≤8) := by
  intro S
  rcases S.eq_empty_or_nonempty with emp|hit
  · simp [emp]
  obtain ⟨w,cap,comp⟩ := quadricRegularRadical_levelCard M sym B bh d v p b r den hit
  let V := (quadricRadicalOutputMap M B).range
  have qhom := quadricRadicalOutput_homogeneous M B bh
  have dims := quadricRadicalOutput_finrank M B ess
  change finrank k V+M.rank=N at dims
  have pos := Fintype.card_pos (α:=k)
  by_cases positive : ∃ Q∈V,eval w Q≠0
  · let W := ternaryLevelKernel V w
    have dim := ternaryLevelKernel_rank V qhom w positive
    change finrank k W+1=finrank k V at dim
    have sub : W≤V := by rintro _ ⟨Q,_,rfl⟩;exact Q.property
    obtain ⟨fin,small⟩ := ternaryQuadrics_regularBase W (by omega) (fun Q hQ ↦ qhom Q (sub hQ)) (unc W sub (by omega))
    have bound := cap.trans ((ternaryQuadratic_levelCard_of_projectiveBase V (by omega) qhom w positive).2 fin small)
    change S.card≤8 at bound
    exact ⟨by omega,fun _ ↦ bound⟩
  push Not at positive
  obtain ⟨finite,degree⟩ := ternaryQuadrics_regularBase V (by omega) qhom (unc V le_rfl (by omega))
  have eq : {x : Vec k 3 | ∀ Q∈V,eval x Q=eval w Q}={x : Vec k 3 | ∀ Q∈V,eval x Q=0} :=
    Set.ext fun x ↦ forall_congr' fun Q ↦ forall_congr' fun h ↦ by rw [positive Q h]
  have coarse := (eq ▸ cap).trans (ternaryQuadratic_zeroLevel_card V qhom finite degree)
  change S.card≤1+4*Fintype.card k at coarse
  refine ⟨by omega,?_⟩
  rintro ⟨c,nc⟩
  have eqn := comp c
  rw [positive _ ⟨c,rfl⟩,mul_zero,add_zero] at eqn
  exact (nc eqn).elim

end DimensionGrowth
