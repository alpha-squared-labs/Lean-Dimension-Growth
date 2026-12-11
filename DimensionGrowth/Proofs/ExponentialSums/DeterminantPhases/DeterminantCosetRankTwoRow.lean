/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankTwoDense
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetNoncyclicRow
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Descent of the rank-two level-five estimates along the original
frequency line, and assembly of the four exceptional levels. -/

public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

def determinantRankTwoSubrow {E : Type} [Field E] (s : Bool) (H A : Mat E 3) : Prop :=
  H.rank=2 ∧ determinantRankTwoTest s H A

theorem determinantCoset_rankTwoSubrow (s : Bool) : determinantCosetLevelFiveProfile
    (fun _ _ H A ↦ determinantRankTwoSubrow s H A) := by
  obtain ⟨b,finite⟩ := determinantRankTwo_finiteGeometry s
  obtain ⟨c,whole⟩ := determinantRankTwo_denseGeometry s
  refine ⟨b+c,4,?_⟩
  intro k E _ _ _ _ _ _ _ F U N model high degree
  have nz : N≠0 := by rintro rfl; rw [rank_zero] at high; omega
  obtain ⟨φ,V,L,R,inj,base,orth,right,kernel,dual⟩ := determinantCoset_dualProjection F U N model nz degree
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat,map_zero] using φ.injective.ne (NeZero.ne (2:E))⟩
  have rk : 2≤(N.map φ).rank := high.trans_eq (determinantFrame_rankMap φ.toRingHom N).symm
  obtain ⟨S,cs,ds,fin⟩ := finite (Alg k) V L
  obtain ⟨T,ct,dt,large⟩ := whole (Alg k) V (N.map φ) L R inj rk orth right kernel
  refine ⟨S,T,cs.enlarge (Nat.le_add_right ..),ds,ct.enlarge (Nat.le_add_left ..),dt,?_⟩
  intro z A _ trace
  let ι := algebraMap k (Alg k)
  let w := extendVec ι z
  let h : Vec k 8 := front z
  let ω : Vec k 8 := back z
  let H := U h
  let Hg := H.map φ
  let B (t : k) := A+t • N
  let C := Finset.univ.filter (fun t : k ↦ determinantRankTwoSubrow s H (B t))
  have geomH : V (extendVec ι h)=Hg := base h
  have coord (t : k) : Fin.append (extendVec ι h) (L ((B t).map φ))=w := by
    rw [dual ω (B t) (determinantCoset_shiftTrace F U N A model ω trace t)]
    exact @Fin.append_castAdd_natAdd 8 8 (Alg k) w
  have point (t : k) (mem : t∈C) : determinantRankTwoTest s Hg ((B t).map φ) := by
    apply (determinantRankTwoTest_iff ..).mpr
    intro i
    have initial := (determinantRankTwoTest_iff ..).mp (Finset.mem_filter.mp mem).2.2 i
    exact (determinantRankTwoEquation_map φ.toRingHom H (B t) s i).symm.trans ((congrArg φ initial).trans φ.map_zero)
  let q := residueSize k
  have pos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have positiveS : 0≤(if w∈S then (4:ℝ)*q^4 else 0) := by split_ifs <;> positivity
  have positiveT : 0≤(if w∈T then q^5 else 0) := by split_ifs <;> positivity
  change (C.card:ℝ)*q^5/q≤(if w∈S then (4:ℝ)*q^4 else 0)+(if w∈T then q^5 else 0)
  rw [show (C.card:ℝ)*q^5/q=(C.card:ℝ)*q^4 by
    rw [show q^5=q^4*q by ring,←mul_assoc,mul_div_cancel_right₀ _ pos.ne']]
  by_cases hit : C.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hit,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact add_nonneg positiveS positiveT
  obtain ⟨t,mem⟩ := hit
  have rank : (V (extendVec ι h)).rank=2 := (congrArg Matrix.rank geomH).trans
    ((determinantFrame_rankMap φ.toRingHom H).trans (Finset.mem_filter.mp mem).2.1)
  by_cases dense : ∀ u : Alg k,determinantRankTwoTest s Hg (A.map φ+u • N.map φ)
  · have inside := large (extendVec ι h) (A.map φ) rank (fun u ↦ by rw [geomH]; exact dense u)
    rw [dual ω A trace] at inside
    have on : w∈T := (@Fin.append_castAdd_natAdd 8 8 (Alg k) w) ▸ inside
    simp only [on,ite_true]
    have cap : (C.card:ℝ)≤q := Nat.cast_le.mpr C.card_le_univ
    exact (mul_le_mul_of_nonneg_right cap (pow_nonneg pos.le _)).trans
      ((show q*q^4=q^5 by ring).le.trans (le_add_of_nonneg_left positiveS))
  · have cap := determinantRankTwo_finiteParameters C ι ι.injective s Hg (A.map φ) (N.map φ)
      (fun r hr ↦ by rw [←determinantCoset_shiftMatrix_map φ A N r]; exact point r hr) (not_forall.mp dense)
    have on := fin (extendVec ι h) ((B t).map φ) rank (by rw [geomH]; exact point t mem)
    rw [coord] at on
    simp only [on,ite_true]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast cap : (C.card:ℝ)≤4) (pow_nonneg pos.le _)).trans
      (le_add_of_nonneg_right positiveT)

theorem determinantCoset_levelFiveRankTwoRow :
    determinantCosetLevelFiveProfile (fun _ _ H A ↦ determinantLevelFiveRankTwo H A) := by
  apply determinantCosetLevelFiveProfile_union (p:=determinantCoset_rankTwoSubrow true)
    (q:=determinantCoset_rankTwoSubrow false)
  rintro E _ H A ⟨rk,test|test⟩
  · exact Or.inl ⟨rk,test⟩
  · exact Or.inr ⟨rk,test⟩

theorem determinantCosets_of_matrixEstimates (descent : Claim.formsOfDeterminant)
    (estimate : Claim.matrixCorrelation) : Claim.determinantCosets :=
  determinantCosets_of_rankTwoLevelFive descent estimate determinantCoset_levelFiveRankTwoRow

end DimensionGrowth
