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
public import DimensionGrowth.Sharp.ShiftShortPlane
import Mathlib.Tactic

/-! Exact endpoint. Adapted from MaskedShiftPrime. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpCongruence

theorem inSmallBox (K : Type) [Field K] [NumberField K]
    (n : ℕ) (A : ℝ) :
    ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ), let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      1 ≤ Real.log Q → ∀ D : Submodule K (Vec K n), planeHeight D ≤ A*B^A →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ P : Finset (Ideal (𝓞 K)),
      (∀ J ∈ P, J ∈ primeDyad K Q) → Q/(16*Real.log Q) ≤ P.card →
      ∀ X : ℝ, 1 ≤ X → X ≤ L →
      ∃ J ∈ P, CardBound {h ∈ shiftPool (K := K) n I (B/X) | (fun i ↦ (h i : K)) ∉ D ∧ inReduction D J h}
        (C*(L/X)^n*Real.log Q/Q) := by
  classical
  let r := ((3:ℝ)^finrank ℚ K)^n
  obtain ⟨H,h₀,shiftCert⟩ := shiftFalse_certificate K n A
  have hH := zero_lt_one.trans_le h₀
  let m := 32*(H/(6/5:ℝ))
  have pm : 0 < m := by dsimp [m]; positivity
  have pr : 0 < r := by dsimp [r]; positivity
  refine ⟨m*r,mul_pos pm pr,?_⟩
  intro B big L Q logOne D height I inI P dyad density X xo xl
  have xp := zero_lt_one.trans_le xo
  have xp' := (one_le_div xp).mpr xl
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1 ≤ L := Real.one_le_rpow bo (by norm_num)
  have qo : 1 ≤ Q := Real.one_le_rpow bo (by norm_num)
  have pq := zero_lt_one.trans_le qo
  have pl := zero_lt_one.trans_le logOne
  have pn : 0 < (P.card:ℝ) := (div_pos pq (by positivity)).trans_le density
  have inverse : 2*(H/(6/5:ℝ))/P.card ≤ m*(Real.log Q/Q) := by
    apply (div_le_iff₀ pn).mpr
    calc
      _ = m*(Real.log Q/Q)*(Q/(16*Real.log Q)) := by dsimp only [m]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left density (mul_nonneg pm.le (div_nonneg pl.le pq.le))
  have width : B/I.absNorm ≤ L := by
    have ip := (Real.rpow_pos_of_pos bp (4/5:ℝ)).trans_le inI.2.2.1
    apply (div_le_iff₀ ip).mpr
    calc
      B = L*B^(4/5:ℝ) := by dsimp only [L]; rw [← Real.rpow_add bp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left inI.2.2.1 (zero_le_one.trans lo)
  have width' : B/X/I.absNorm ≤ L/X := by rw [div_right_comm]; gcongr
  let Z := {h ∈ shiftPool (K := K) n I (B/X) | (fun i ↦ (h i : K)) ∉ D}
  have sb : CardBound Z (r*(L/X)^n) := (shiftPool_count n inI.1 (by positivity) xp' width').subset (fun _ h ↦ h.1)
  let S := sb.1.toFinset
  have ns : (S.card:ℝ) ≤ r*(L/X)^n := by simpa only [S,← Set.ncard_eq_toFinset_card] using sb.2
  have cert (h) (hh : h ∈ S) : ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ B^H ∧
      ∀ J ∈ P, inReduction D J h → z ∈ J := by
    obtain ⟨sh,out⟩ := sb.1.mem_toFinset.mp hh
    obtain ⟨z,nz,sz,test⟩ := shiftCert B big D height h
      ⟨sh.2.1,fun i v ↦ (sh.2.2 i v).trans (div_le_self bp.le xo)⟩ out
    exact ⟨z,nz,sz,fun J _ ↦ test J⟩
  have p := mul_pos pr (pow_pos (zero_lt_one.trans_le xp') n)
  obtain ⟨J,mem,hj,_⟩ := shiftPrime_simultaneous S S P (Finset.card_pos.mp (Nat.cast_pos.mp pn))
    (fun h J ↦ inReduction D J h) (fun h J ↦ inReduction D J h) (β := (6/5:ℝ)) (H := H)
    (by linarith : 1 < B) (by norm_num) hH.le p p ns ns dyad cert cert
  let w := Real.log Q/Q
  refine ⟨J,mem,?_⟩
  have eq : {h ∈ shiftPool (K := K) n I (B/X) | (fun i ↦ (h i : K)) ∉ D ∧ inReduction D J h} =
      (S.filter (fun h ↦ inReduction D J h) : Set _) := by
    ext h
    simp only [S,Finset.mem_coe,Finset.mem_filter,Set.Finite.mem_toFinset,Z,Set.mem_ofPred_eq,and_assoc]
  rw [eq]
  refine ⟨Finset.finite_toSet _,?_⟩
  rw [Set.ncard_coe_finset]
  calc
    _ ≤ (m*w)*(r*(L/X)^n) := hj.trans (mul_le_mul_of_nonneg_right inverse p.le)
    _ = _ := by dsimp only [w]; ring

end DimensionGrowth.SharpCongruence
