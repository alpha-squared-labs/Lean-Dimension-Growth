/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicLevel
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential

/-! Original nine-variable regular centres on the conic-image chart where
the distinguished y is independent of the two binary covectors. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
theorem nineRankThree_conicTransverse_regularRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
      ∀ (F : Poly k 9), F.IsHomogeneous 3 → effective F=9 → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
      ∀ (B : Fin 6 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      (∀ (a : M.mulVecLin.ker) (t : Vec k 3),eval t (quadricRadicalOutputMap M B a)=eval (flagTailLift (Fin.tail t)) (quadricRadicalOutputMap M B a)) →
      ∀ (C : Poly k 3),C.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z C) x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
          (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
          (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) A b := by
  obtain ⟨K,p,kp,pair⟩ := quadricOddTorus_boundedLineSum 6
  obtain ⟨A,b,p',ap,rows⟩ := nineRegular_selectedPhysicalRows projection K kp.le
  refine ⟨A,b,max (max p p') 3,ap,?_⟩
  intro k _ _ _ _ char F hom full M sym rank B bh axis C ch model ψ nt
  let T (z : Vec k (9+9)) (s : Vec k 2) := quadricPhysicalPair F ψ (front z) (back z) s
  have size (z : Vec k (9+9)) (s : Vec k 2) : ‖T z s‖≤K*residueSize k^(5:ℝ) := by
    by_cases good : s 0*s 1*(s 0+s 1)≠0
    swap
    · change ‖quadricPhysicalPair F ψ (front z) (back z) s‖≤_
      rw [quadricPhysicalPair,ite_eq_right good,norm_zero]
      exact mul_nonneg kp.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    let h := front (n:=9) z
    let w := back (m:=9) z
    let σ := s 0+s 1
    let ρ := s 1/σ
    let f := w+(σ*ρ*(1-ρ)) • gradientAt F h
    let v := front (m:=6) (n:=3) f
    let l := back (m:=6) (n:=3) f
    let j := back (m:=6) (n:=3) h
    have den : σ≠0 := right_ne_zero_of_mul good
    have big : 3<ringChar k := (le_max_right ..).trans_lt char
    have size := big.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
    have ess := quadricZeroCentre_tangentEssential_of_effective size F hom full M sym B _ model
    obtain ⟨Y,cap,compat⟩ := nineRankThree_conicTransverse_lines M sym rank B bh ess axis σ den v
    have est := pair k (by omega) F M sym (rank ▸ by decide) B bh C ch model
      σ den v l (-(ρ*j 0)) ((1-ρ)*j 0) Y cap compat ψ nt
    rw [rank] at est
    norm_num at est
    rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    change ‖quadricPhysicalPair F ψ h w s‖≤_
    rw [quadricPhysicalPair_centre hom ψ h w s good,norm_mul,AddChar.norm_apply,one_mul]
    exact est
  have bound := rows k (by omega) F hom ψ nt T (fun _ _ ↦ Or.inr rfl) size
  simpa only [T,quadricPhysical_regularAverage] using bound

end DimensionGrowth
