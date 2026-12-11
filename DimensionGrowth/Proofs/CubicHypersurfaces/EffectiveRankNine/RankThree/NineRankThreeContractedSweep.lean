/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeContractedLevels
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFiveRadicalRows

/-! Away from the free locus of each of three fixed exceptional-direction
tests, no first scalar admits more than three thick second scalars. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_threeTest_bound {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=3) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (regular : ∀ L : Poly k 3,L.IsHomogeneous 1 → L≠0 → ∃ Q∈(quadricRadicalOutputMap M B).range,¬L∣Q)
    (c : Fin 3 → M.mulVecLin.ker) (test : ∀ w : Vec k 3,(∀ i,eval w (quadricRadicalOutputMap M B (c i))≠0) →
      {x : Vec k 3 | ∀ Q∈(quadricRadicalOutputMap M B).range,eval x Q=eval w Q}.ncard≤8)
    (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (d v : Vec k 6) (p l : Vec k 3)
    (ordinary : ∀ i,¬((c i).val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B (c i))=0)) :
    ‖quadricRegularCentreScalarPiece F O ψ d v p l‖≤32*residueSize k^(9/2:ℝ) := by
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let exc (i : Fin 3) (b : k) := univ.filter (spike M B {c i} v p b)
  have one (i b) : (exc i b).card≤1 := spikeUnique M B {c i} v p (by simpa using ordinary i) b
  let thick (b : k) := univ.biUnion (fun i ↦ exc i b)
  have three (b) : (thick b).card≤3 := (card_biUnion_le.trans (sum_le_sum (fun i _ ↦ one i b))).trans (by simp)
  let K (b r : k) : ℝ := 8+if r∈thick b then 8*q else 0
  have bound := quadricRegularCentre_bound_of_scalarFibreCards F M sym B C model O ψ nt odd d v p l K
    (fun b r ↦ by dsimp [K];split <;> positivity) (by
      intro b r live
      have den := right_ne_zero_of_mul live
      let T := univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
      by_cases yes : r∈thick b
      · have coarse : T.card≤8*Fintype.card k := quadricRadical_unfactoredLevel_card M sym (by omega) B bh ess regular d v p b r den
        rw [show K b r=8+8*q from by simp [K,yes]]
        apply le_trans (b:=8*q) _ (le_add_of_nonneg_left (by norm_num))
        change (T.card:ℝ)≤8*(Fintype.card k:ℝ);exact_mod_cast coarse
      · rw [show K b r=8 from by simp [K,yes]]
        have cap : T.card≤8 := by
          rcases T.eq_empty_or_nonempty with empty|hit
          · simp [empty]
          obtain ⟨w,le,eq⟩ := quadricRegularRadical_levelCard M sym B bh d v p b r den hit
          apply le.trans (test w ?_)
          intro i zero
          apply yes
          refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,live,?_⟩⟩
          rintro a (rfl : a=c i)
          simpa only [zero,mul_zero,add_zero] using eq (c i)
        exact_mod_cast cap)
  have fixed (b : k) : (∑ r : k,K b r)≤32*q := by
    simp only [K,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←sum_filter,filter_mem_eq_inter,univ_inter]
    have cap : ((thick b).card:ℝ)≤3 := by exact_mod_cast three b
    change q*8+_≤32*q
    nlinarith [mul_le_mul_of_nonneg_right cap (show 0≤8*q by positivity)]
  have all := sum_le_sum (fun b (_ : b∈(univ : Finset k)) ↦ fixed b)
  simp only [sum_const,card_univ,nsmul_eq_mul] at all
  rw [rank] at bound
  change _≤32*q^(9/2:ℝ)
  apply bound.trans
  change q⁻¹^2*(∑ b : k,∑ r : k,K b r)*q^(6-3/2:ℝ)≤32*q^(9/2:ℝ)
  rw [show (6-3/2:ℝ)=9/2 by norm_num]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg qp.le _)
  apply (mul_le_mul_of_nonneg_left all (sq_nonneg q⁻¹)).trans_eq
  change q⁻¹^2*(q*(32*q))=32
  field_simp

end DimensionGrowth
