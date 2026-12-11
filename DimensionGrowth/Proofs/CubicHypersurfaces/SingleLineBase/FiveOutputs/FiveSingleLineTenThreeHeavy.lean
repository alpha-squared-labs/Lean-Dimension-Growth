/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenLargeFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenWeights

/-! Removal of every four-heavy nine-variable quotient in the original ten coordinates. -/
public noncomputable section
open Module
namespace DimensionGrowth

@[expose] def fiveSingleLineTenThreeHeavyRemaining (K : Type) [Field K] [NumberField K]
    (A D M : ℝ) : Family K 10 :=
  fun F B ↦ fiveSingleLineTenRemaining K D M F B ∧
    (¬∃ S : Submodule K (Vec K 10), finrank K S=5 ∧ (S:Set _)⊆singularCone F ∧
      planeHeight S≤D*B^(3/2:ℝ)) ∧
    (¬∃ S : Submodule K (Vec K 10), finrank K S=5 ∧ (S:Set _)⊆singularCone F ∧
      planeHeight S≤D*B^(3:ℝ) ∧ finiteProjectiveLowPolars F S) ∧
    ∀ (G : Poly K 9) (w : Vec ℝ 9), quotientFrame F A G w →
      w (Tuple.sort w 0) + 2*w (Tuple.sort w 5) ≤ 1

theorem fiveSingleLineFinite_ten_iff_threeHeavy (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 10 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 10 (fiveSingleLineTenThreeHeavyRemaining K A D M)
        := by
  rw [fiveSingleLineFinite_ten_iff_weightedRemaining]
  constructor
  · intro all A au D du
    obtain ⟨M,mu,count⟩ := all A au D du
    exact ⟨M,mu,count.monoFamily fun _ _ _ ⟨h,_,_,light⟩ ↦
      ⟨h,fun G w fr heavy ↦ (not_lt_of_ge (light G w fr) heavy).elim⟩⟩
  intro all A au D du
  obtain ⟨T,tu,spaces⟩ := fiveSingleLine_ten_fiveSpaceProjective K D du
  obtain ⟨U,_,finite⟩ := finiteProjectiveLowPolars_projective K 10 5 (by decide) D du
  obtain ⟨R,_,rest⟩ := all A au D du
  let M := max T (max U R)
  refine ⟨M,tu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (spaces.union (finite.union rest)) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨⟨cod,model,lo,hi,free,four⟩,heavySpace⟩
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have shrink {r : ℝ} (le : r≤M) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le bp.le)⟩
  apply count F geo B two
  by_cases small : ∃ S : Submodule K (Vec K 10), finrank K S=5 ∧ (S:Set _)⊆singularCone F ∧
    planeHeight S≤D*B^(3/2:ℝ)
  · obtain ⟨N,normal,line,gen,fib,_⟩ := model
    have coeff := hi.le.trans ((Real.rpow_le_rpow_of_exponent_le one (by norm_num :
      (19/25:ℝ)≤1)).trans_eq
      (Real.rpow_one B))
    exact Or.inl ⟨⟨N,normal,line,gen,fib⟩,coeff,shrink (le_max_left ..),small⟩
  right
  by_cases cuts : ∃ S : Submodule K (Vec K 10), finrank K S=5 ∧ (S:Set _)⊆singularCone F ∧
      planeHeight S≤D*B^(3:ℝ) ∧ finiteProjectiveLowPolars F S
  · obtain ⟨S,dim,sing,price,fin⟩ := cuts
    exact Or.inl ⟨shrink ((le_max_left ..).trans (le_max_right ..)),S,by omega,sing,
      by convert price using 2 <;> norm_num,fin⟩
  refine Or.inr ⟨⟨cod,model,lo,hi,shrink
    ((le_max_right ..).trans (le_max_right ..)),four⟩,small,cuts,?_⟩
  intro G w fr
  by_contra! heavy
  obtain ⟨_,S,dim,sing,height,_⟩ := heavySpace G w fr heavy
  apply small ⟨S,dim,sing,height.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans du)
  calc (coeffHeight F)^(11/6:ℝ) ≤ (B^(19/25:ℝ))^(11/6:ℝ) :=
         Real.rpow_le_rpow (Height.mulHeight_pos _).le hi.le (by norm_num)
       _ ≤ B^(3/2:ℝ) :=
         by rw [←Real.rpow_mul bp.le]; exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)

end DimensionGrowth
