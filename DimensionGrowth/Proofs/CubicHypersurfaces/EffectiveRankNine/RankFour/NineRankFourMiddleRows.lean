/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourFreeSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourFiniteScalars
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourQuadraticScalars
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalScalarProjection

/-! The weight-eleven support on the physical radical cut projects to
codimension four. This gives the middle row for every selector of free
original parameters on which the averaged amplitude is O(q^(11/2)). -/
public noncomputable section
open Module MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
open Pencil

theorem free_middle_rows (projection : Claim.projectScalarStrata) (K : ℝ) (kn : 0≤K) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
      ∀ (B : Fin 6 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (P : Vec k (9+9) → Prop),
      (∀ z,P z → free M B (front (n:=3) (back z)) (back (m:=6) (front z))) →
      let G (z : Vec k (9+9)) := quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
        (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
        (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))
      (∀ z,P z → ‖G z‖≤K*residueSize k^(11/2:ℝ)) → fitsFifth (fun z ↦ if P z then G z else 0) A b := by
  obtain ⟨e,p,A,cut⟩ := nineRankFour_free_highSupport
  let D := max (max K 2) (A:ℝ)
  have kd : K≤D := (le_max_left K 2).trans (le_max_left ..)
  have dp : 0≤D := kn.trans kd
  obtain ⟨R,b,rp,project⟩ := MovingRadical.supportedScalarProjection_unmasked projection 7 e 39 4 3
    (by decide) (by decide) (by decide) 5 (11/2) D dp (by norm_num) (by norm_num)
  refine ⟨R,b,max p 2,rp,?_⟩
  intro k _ _ _ char F hom M sym rk B bh ess C model ψ nt P picked G bound
  obtain ⟨U,cu,ju,mem⟩ := quadricRadical_freeQuadricSupport M B bh ess (by omega)
  have two := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rk,finrank_fin_fun] at two
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show M.mulVecLin.ker≠⊥ from
    fun z ↦ by rw [z,finrank_bot] at two;omega)
  let c : M.mulVecLin.ker := ⟨u,hu⟩
  have hit : ∃ t : Vec k 3,eval t (quadricRadicalOutputMap M B c)≠0 := by
    by_contra! zero;exact nu (ess u hu (fun t ↦ (quadricRadicalOutput_eval M B c t).symm.trans (zero t)))
  obtain ⟨S,cs,js,off⟩ := cut k (by omega) F hom M sym B bh C model c hit ψ nt
  let X (z : Vec k 18) (s : Vec k 2) := if P z then quadricPhysicalPair F ψ (front (n:=9) z) (back (m:=9) z) s else 0
  have mean (z : Vec k 18) : scalarPlaneAverage (X z)=if P z then G z else 0 := by
    by_cases yes : P z
    · simpa only [X,yes,ite_true,G] using
        quadricPhysical_regularAverage F ψ (front (n:=9) z) (back (m:=9) z)
    · simp [X,yes,scalarPlaneAverage]
  have odd : ringChar k≠2 := by omega
  have zero (s : ℝ) : ‖(0:ℂ)‖≤D*residueSize k^s := norm_zero.trans_le (mul_nonneg dp (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have fit := project k U S X cu (by simpa only [rk,Nat.reduceSub,Nat.reduceAdd] using ju) cs js (by
    intro z active
    have yes : P z := by by_contra no;exact active (by simp [mean,no])
    have point := mem (front (n:=3) (front (n:=9) z)) _ _
      (back (m:=6) (back (m:=9) z)) (picked z yes)
    have join {m n : ℕ} (w : Vec k (m+n)) : Fin.append (front (n:=n) w) (back (m:=m) w)=w :=
      Fin.append_castAdd_natAdd
    simpa only [join] using point) (by
    intro z;rw [mean];split_ifs with yes
    · exact (bound z yes).trans (mul_le_mul_of_nonneg_right kd (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · exact zero _) (by
    intro z s
    by_cases yes : P z
    swap
    · rw [show X z s=0 from ite_eq_right yes];exact zero _
    rw [show X z s=_ from ite_eq_left yes]
    have coarse := coarse_pair F M sym rk B bh ess C model ψ nt odd (front (n:=9) z) (back (m:=9) z) s
    rw [show (5:ℝ)+1=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact coarse.trans (mul_le_mul_of_nonneg_right ((le_max_right K 2).trans (le_max_left ..))
      (pow_nonneg (Nat.cast_nonneg _) _))) (by
    intro z s miss;by_cases yes : P z
    · rw [show X z s=_ from ite_eq_left yes]
      exact (off z s ((picked z yes) c).1 ((picked z yes) c).2 miss).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · rw [show X z s=0 from ite_eq_right yes];exact zero _)
  simpa only [mean] using fit

end DimensionGrowth.NineRankFour
