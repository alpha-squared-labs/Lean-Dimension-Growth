/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftCorrelation
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftPrime
public import DimensionGrowth.Sharp.ShiftEnlarge
import Mathlib.Tactic

/-! Exact endpoint. Adapted from MaskedShiftPrime. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open SharpCongruence SharpNear Filter

def sharpShiftCount {K : Type} [Field K] [NumberField K] {n : ℕ}
    (D : Submodule K (Vec K n)) (I J : Ideal (𝓞 K)) (B C : ℝ) : Prop :=
  let L := B^(1/5:ℝ)
  let Q := B^(6/5:ℝ)
  (∃ U ≤ D, finrank K U = 2 ∧ relMinimum U 2 ≤ C*L) ∨
    CardBound {h ∈ shiftPool (K:=K) n I B | inReduction D J h} (C*L^n/Q)

/-- A prescribed additional certificate can include any fixed number of good reduction tests. -/
def Claim.cubicCongruence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → ∀ A T : ℝ,
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ B ≥ B₀,
      ∀ D : Submodule K (Vec K n), D ≠ ⊤ → planeHeight D ≤ A*B^A →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ t : 𝓞 K, t≠0 → ((Ideal.span {t}).absNorm:ℝ) ≤ B^T →
        ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J ≠ I ∧ t∉J ∧ sharpShiftCount D I J B C

theorem Result.cubicCongruence : Claim.cubicCongruence := by
  intro K _ _ n hn A T
  obtain ⟨H,hH,certificate⟩ := shiftFalse_certificate K n A
  obtain ⟨a,ha,plane⟩ := shortPlane K n
  obtain ⟨b,hb,counts⟩ := inSmallBox K n A
  obtain ⟨c,hc,manyDirs⟩ := SharpCongruence.full K n
  let C := max a (max c (packConst K n*(a+b*(6*n))))
  have ac : a ≤ C := le_max_left ..
  have growth := tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)
  obtain ⟨B₀,high⟩ := eventually_atTop.mp (((eventually_ge_atTop (2:ℝ)).and
    ((Real.tendsto_log_atTop.comp growth).eventually_ge_atTop 1)).and
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop 2).and
    (shiftPrime_retainedPool K (by norm_num : (0:ℝ)<6/5)
      (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hH) (le_max_left 0 T)))))
  refine ⟨C,B₀,ha.trans ac,?_⟩
  intro B enough D ne height I smallPrime t nt st
  let L := B^(1/5:ℝ)
  let Q := B^(6/5:ℝ)
  obtain ⟨⟨big,logOne⟩,separate,many⟩ := high B enough
  have bp : 0 < B := by linarith
  have bo : 1 ≤ B := by linarith
  obtain ⟨x,box,out⟩ := outside K n D ne B bo
  obtain ⟨z,nz,sz,reduce⟩ := certificate B big D height x box out
  have size : ((Ideal.span {z*t}).absNorm:ℝ) ≤ B^(H+max 0 T) := by
    rw [← Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp]
    exact mul_le_mul sz (st.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right ..)))
      (Nat.cast_nonneg _) (Real.rpow_nonneg bp.le _)
  obtain ⟨P,good,density⟩ := many (z*t) (mul_ne_zero nz nt) size
  obtain ⟨X,xo,xl,budget⟩ := scale hn bo
  obtain ⟨J,inP,shifts⟩ := counts B big logOne D height I smallPrime P
    (fun J mem ↦ (good J mem).1) density X xo xl
  obtain ⟨inJ,survives⟩ := good J inP
  have goodZ : z ∉ J := fun mem ↦ survives (J.mul_mem_right t mem)
  have goodT : t ∉ J := fun mem ↦ survives (J.mul_mem_left z mem)
  have diff : J ≠ I := by
    rintro rfl
    have sep : 2*B^(4/5:ℝ) < Q := calc
      _ < B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right separate (Real.rpow_pos_of_pos bp _)
      _ = Q := by rw [← Real.rpow_add bp]; norm_num [Q]
    exact sep.not_ge (inJ.2.2.1.trans smallPrime.2.2.2)
  refine ⟨J,inJ,diff,goodT,?_⟩
  let : J.IsMaximal := inJ.2.1.isMaximal inJ.1
  let : I.IsMaximal := smallPrime.2.1.isMaximal smallPrime.1
  have lo : 1 ≤ L := Real.one_le_rpow bo (by norm_num)
  have lp := zero_lt_one.trans_le lo
  have qp : 0 < Q := Real.rpow_pos_of_pos bp _
  rcases plane B bo I smallPrime D with ⟨U,sub,rk,mn⟩ | few
  · exact Or.inl ⟨U,sub,rk,mn.trans (mul_le_mul_of_nonneg_right ac lp.le)⟩
  right
  let V := hits D I J
  have width : B/I.absNorm ≤ L := by
    have ip := (Real.rpow_pos_of_pos bp (4/5:ℝ)).trans_le smallPrime.2.2.1
    apply (div_le_iff₀ ip).mpr
    calc
      B = L*B^(4/5:ℝ) := by dsimp only [L]; rw [← Real.rpow_add bp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left smallPrime.2.2.1 lp.le
  have eq : {h ∈ shiftPool (K:=K) n I B | inReduction D J h} = layer V B := Set.ext fun _ ↦ layer_iff.symm
  rw [eq]
  by_cases full : Submodule.span K (emb '' layer V B)=⊤
  · have pick := liftOutside D I J diff x fun h ↦ goodZ (reduce J h)
    apply (manyDirs I J D B L Q bp lo qp smallPrime.1 inJ.1 width inJ.2.2.1 pick full).weaken
    have cc : c ≤ C := (le_max_left ..).trans (le_max_right ..)
    gcongr
  have small := few.union shifts
  have le := div_le_self bp.le xo
  have sub : layer V (B/X) ⊆ {h ∈ shiftPool (K:=K) n I B | emb h ∈ D} ∪
      {h ∈ shiftPool (K:=K) n I (B/X) | emb h ∉ D ∧ inReduction D J h} := by
        intro h hh
        obtain ⟨p,r⟩ := layer_iff.mp hh
        by_cases mem : emb h ∈ D
        · exact Or.inl ⟨⟨p.1,p.2.1,fun i v ↦ (p.2.2 i v).trans le⟩,mem⟩
        · exact Or.inr ⟨p,mem,r⟩
  have fin : (layer V B).Finite := (shiftPool_count n smallPrime.1 bp.le lo width).1.subset
    fun _ h ↦ (layer_iff.mp h).1
  have xp := zero_lt_one.trans_le xo
  apply (SharpCongruence.proper V (div_pos bp xp) le fin full (small.subset sub)).weaken
  apply (budget a b (packConst K n) (zero_le_one.trans ha) hb.le (packPos K n).le).trans
  have kc : packConst K n*(a+b*(6*n)) ≤ C := (le_max_right ..).trans (le_max_right ..)
  gcongr

end DimensionGrowth
