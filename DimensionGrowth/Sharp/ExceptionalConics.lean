/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicDichotomy
public import DimensionGrowth.Sharp.RealHeightSum
public import DimensionGrowth.Sharp.CappedDivisors
public import DimensionGrowth.Sharp.BadConicPlanes
import Mathlib.Tactic

/-! Counting the exceptional conics with no restriction on the dimension
of their parameter spaces. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpConic

def Claim.quarticExceptionalConics : Prop :=
  (∀ r : ℝ, 6 ≤ r → 5/3+(r+1-2/3)*(1-3/r+3/r^3) < r-1) ∧
  ∀ (K : Type) [Field K] [NumberField K] (η : ℝ), 0 < η →
    ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm 4 F → ∀ T ≥ (2:ℝ),
    ∀ S : Finset (Ideal (Poly K 4)), ↑S ⊆ quarticConics F →
    ∀ u ≥ (1:ℝ), (S.card:ℝ) ≤ u →
      CardBound (atHeight {p : Point K 4 | ∃ I ∈ S, p ∈ idealPoints I} T)
        (C*T^η*(u + T*u^(8/9:ℝ)))

theorem Result.quarticExceptionalConics : Claim.quarticExceptionalConics := by
  refine ⟨?_,?_⟩
  · intro r hr
    obtain ⟨z,hz,rfl⟩ := le_iff_exists_nonneg_add.mp hr
    apply sub_pos.mp
    field_simp
    ring_nf
    positivity
  intro K _ _ η hη
  obtain ⟨A,ha,choose⟩ := quarticBadConicPlanes K
  obtain ⟨c,hc,count⟩ := sharpConicHeight K η hη
  obtain ⟨L,hl,sum⟩ := weights (ι:=Ideal (Poly K 4)) (9/4) A (by norm_num) ha
  refine ⟨c*(1+L),by positivity,?_⟩
  intro F geo T ht S con u hu size
  have tp : 0 < T := by linarith
  have up := zero_lt_one.trans_le hu
  obtain ⟨Ψ,data,family⟩ := choose F geo
  let h V := coeffHeight (Ψ V)
  have total := sum S h (fun _ ↦ Height.one_le_mulHeight _) (fun R hr ↦
    (family R hr).subset (fun V mem ↦ ⟨con mem.1,mem.2⟩)) u hu size
  rw [show (1-1/(4*(9/4)):ℝ) = 8/9 by norm_num] at total
  let w V := c*T^η*(1+T*(h V)^(-1/4:ℝ))
  have cost := SharpCaps.sumCover S (fun I ↦ atHeight (descPoints (K:=K) (zeroLocus (Alg K) I)) T) w
    (fun V hv ↦ count _ (Ψ V) (data V (con hv)).1 (data V (con hv)).2 T ht)
  refine (cost.subset ?_).weaken ?_
  · rintro p ⟨⟨I,hi,hp⟩,le⟩
    refine ⟨I,hi,?_,le⟩
    intro g hg
    let ι := algebraMap K (Alg K)
    have eq : eval₂Hom (RingHom.id K) p.rep g = 0 := hp g hg
    have lift := congrArg ι eq
    rw [map_eval₂Hom,RingHom.comp_id,map_zero] at lift
    exact lift
  · unfold w
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,←Finset.mul_sum]
    calc
      _ ≤ c*T^η*(u+T*(L*u^(8/9:ℝ))) := mul_le_mul_of_nonneg_left
        (add_le_add size (mul_le_mul_of_nonneg_left total tp.le)) (by positivity)
      _ ≤ _ := by
        linarith only [show 0 ≤ c*L*T^η*u by positivity,
          show 0 ≤ c*T^η*T*u^(8/9:ℝ) by positivity]

end DimensionGrowth
