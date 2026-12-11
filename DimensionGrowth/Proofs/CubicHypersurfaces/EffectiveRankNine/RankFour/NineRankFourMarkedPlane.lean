/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRegularFibres

/-! The marked-factor plane contributes no regular centres. The residual
normal line and every nonzero level have at most eight q points. -/
public noncomputable section
open Module MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
open Pencil

theorem regular_rows_of_markedFactor (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
      ∀ (B : Fin 6 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      (∀ P∈(quadricRadicalOutputMap M B).range,X 0∣P) → ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
          (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
          (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) A b := by
  obtain ⟨A,b,p,nn,rows⟩ := nineRegular_selectedPhysicalRows projection 8 (by norm_num)
  refine ⟨A,b,max p 2,nn,?_⟩
  intro k _ _ _ char F hom M sym rk B bh ess div C model ψ nt
  let T (z : Vec k 18) := quadricPhysicalPair F ψ (front (n:=9) z) (back (m:=9) z)
  have size (z : Vec k 18) (s : Vec k 2) : ‖T z s‖≤8*residueSize k^(5:ℝ) := by
    let h : Vec k 9 := front (n:=9) z
    let w : Vec k 9 := back (m:=9) z
    let d : Vec k 6 := front (n:=3) h
    let v : Vec k 6 := front (n:=3) w
    let p : Vec k 3 := back (m:=6) h
    let l : Vec k 3 := back (m:=6) w
    by_cases live : s 0*s 1*(s 0+s 1)≠0
    swap
    · change ‖quadricPhysicalPair F ψ h w s‖≤_
      rw [quadricPhysicalPair,ite_eq_right live,norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have K := regularFibreBound F M sym B C model ψ nt (by omega) d v p l s
    dsimp only at K
    rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v l=w from Fin.append_castAdd_natAdd,rk] at K
    have count := marked_card M sym rk B bh ess div d v p (s 0) (s 1) (right_ne_zero_of_mul live)
    let Z := univ.filter fun t : Vec k 3 ↦ quadricCentreCoefficient t p (s 0) (s 1)≠0 ∧ quadricCentreFrequency M B d v t p (s 0) (s 1)∈M.mulVecLin.range
    have limit : (Z.card:ℝ)≤8*residueSize k := by change (Z.card:ℝ)≤8*(Fintype.card k:ℝ);exact_mod_cast count
    change ‖T z s‖≤(Z.card:ℝ)*residueSize k^((6:ℝ)-4/2) at K
    rw [show (6:ℝ)-4/2=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at K
    rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact K.trans ((mul_le_mul_of_nonneg_right limit (pow_nonneg (show 0≤residueSize k from Nat.cast_nonneg _) 4)).trans_eq (by ring))
  have fit := rows k (by omega) F hom ψ nt T (fun _ _ ↦ Or.inr rfl) size
  simpa only [T,quadricPhysical_regularAverage] using fit

end DimensionGrowth.NineRankFour
