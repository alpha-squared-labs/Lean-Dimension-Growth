/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicFlatLine
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicAxialFrequency

/-! A line above the Weil bound has full tangent compatibility and
forces the flat-phase tests for every choice of lifts. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricConic_highLine_ranges {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (odd : ringChar k≠2) (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (σ : k) (ns : σ≠0) (v : Vec k N) (l t u : Vec k 3) (nt₀ : t 0≠0) (yu : u 0=0)
    (ψ : AddChar k ℂ) (nt : ψ≠1)
    (high : 3*residueSize k^((N:ℝ)-M.rank/2+1/2)<‖∑ a : k,quadricCentredRay F ψ σ v l (t+a • u)‖) :
    v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ∧
      σ • quadricAxialMixed B t u∈M.mulVecLin.range ∧ σ • quadricZeroCentreOutputs B u∈M.mulVecLin.range := by
  let H := v+σ • quadricZeroCentreOutputs B t
  let W := σ • quadricAxialMixed B t u
  let Z := σ • quadricZeroCentreOutputs B u
  let S := univ.filter fun a : k ↦ H+a • W+a^2 • Z∈M.mulVecLin.range
  rcases quadricAxial_range_or_two M sym H W Z with all|small
  · exact all
  apply False.elim (high.not_ge ?_)
  let q := residueSize k
  let f (a : k) := quadricCentredRay F ψ σ v l (t+a • u)
  have y (a : k) : (t+a • u) 0=t 0 := by simp [yu]
  have live (a : k) : quadricCentreCoefficient (t+a • u) 0 σ 0≠0 := by simp [quadricCentreCoefficient,y,ns,nt₀]
  have compatible (a : k) : a∈S ↔ v+σ • quadricZeroCentreOutputs B (t+a • u)∈M.mulVecLin.range := by
    rw [quadricAxial_frequency B bh];simp [S,H,W,Z]
  have gone (a : k) (miss : a∉S) : f a=0 := quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt odd σ ns v l _
    ((y a).trans_ne nt₀) (fun hit ↦ miss ((compatible a).mpr hit))
  have on (a : k) (hit : a∈S) : ‖f a‖=q^((N:ℝ)-M.rank/2) := by
    have good := (quadricRegularCentre_tangentSum ψ nt odd M sym B C 0 v (t+a • u) 0 l σ 0 (live a)).2
      (by simpa only [quadricCentreFrequency,zero_add,zero_smul,add_zero,mulVec_zero,smul_zero] using (compatible a).mp hit)
    simpa only [f,quadricCentredRay,quadricCentrePhase,zero_mul,add_zero,model] using good
  have qo : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  change ‖∑ a : k,f a‖≤_
  rw [←sum_subset (subset_univ S) (fun a _ miss ↦ gone a miss)]
  have estimate := (norm_sum_le (s:=S) (f:=f)).trans (sum_le_sum (fun a mem ↦ (on a mem).le))
  rw [sum_const,nsmul_eq_mul] at estimate
  have count : (S.card:ℝ)≤3 := by exact_mod_cast small.trans (by decide : 2≤3)
  exact (estimate.trans (mul_le_mul_of_nonneg_right count (Real.rpow_nonneg (zero_le_one.trans qo) _))).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le qo (by linarith : (N:ℝ)-M.rank/2≤(N:ℝ)-M.rank/2+1/2)) (by norm_num))

end DimensionGrowth
