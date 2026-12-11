/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenMixedPolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenTernaryCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! The ternary four-monomial polar system also fits the height budget
of the ten-coordinate box at the original coefficient cutoff. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem tenThreeHeavy_ternaryProjective (K : Type) [Field K] [NumberField K] (A : ℝ) (au : 1≤A) :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singularCodim F 3 ∧ effective F=9 ∧ coeffHeight F≤B^(19/25:ℝ) ∧
      shortFree F (M*B) ∧ ∃ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w ∧
      let σ := Tuple.sort w
      w (σ 0)+2*w (σ 5)≤1 ∧ 1<w (σ 0)+2*w (σ 6) ∧
      Submodule.span K (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G))≤elevenThreeHeavySpan K σ) := by
  let I := LinearEquiv.refl K (Vec K 10)
  obtain ⟨M,mu,project⟩ := projectiveBoxInCoordinates I
  refine ⟨M,mu,fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := ternaryPolar_budgetedBox K 10 (by decide) A ε au ep
  have mp := zero_lt_one.trans_le mu
  refine ⟨C*M^(8+ε),mul_pos cp (Real.rpow_pos_of_pos mp _),?_⟩
  rintro F geo B two ⟨cod,eff,upper,free,G,w,fr,light,heavy,mask⟩
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have inc := le_mul_of_one_le_left bp.le mu
  have fh := upper.trans ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one B))
  have cap : (coeffHeight F)^(5/2:ℝ)≤(M*B)^(2:ℝ) := calc
    _ ≤ (B^(19/25:ℝ))^(5/2:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le upper (by norm_num)
    _ ≤ B^(2:ℝ) := by rw [←Real.rpow_mul bp.le];exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow bp.le inc (by norm_num)
  have raw := count F G w (M*B) geo cod eff (two.trans inc) (fh.trans inc)
    (by simpa only [show 10-8=2 by decide,Real.rpow_two] using cap)
    (by simpa only [Nat.cast_ofNat,show ((10:ℝ)-6)/2=2 by norm_num] using cap) free fr light heavy mask
  have points := project F geo.1 B bo
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (raw.2.trans_eq
    (by norm_num; rw [Real.mul_rpow mp.le bp.le,←mul_assoc]))⟩

@[expose] def fiveSingleLineTenOutsideTernary (K : Type) [Field K] [NumberField K] (A D M : ℝ) : Family K 10 :=
  fun F B ↦ fiveSingleLineTenMixedRemaining K A D M F B ∧
    ∀ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w → let σ := Tuple.sort w
      w (σ 0)+2*w (σ 5)≤1 → 1<w (σ 0)+2*w (σ 6) →
      ¬Submodule.span K (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G))≤elevenThreeHeavySpan K σ

theorem fiveSingleLineFinite_ten_iff_outsideTernary (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 10 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 10 (fiveSingleLineTenOutsideTernary K A D M) := by
  rw [fiveSingleLineFinite_ten_iff_mixedPolars]
  constructor
  · intro all A au D du
    obtain ⟨M,mu,points⟩ := all A au D du
    exact ⟨M,mu,points.monoFamily fun _ _ _ h ↦ h.1⟩
  intro all A au D du
  obtain ⟨N,nu,ternary⟩ := tenThreeHeavy_ternaryProjective K A au
  obtain ⟨R,_,rest⟩ := all A au D du
  let M := max N R
  refine ⟨M,nu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (ternary.union rest) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨⟨⟨cod,model,lower,upper,free,four⟩,five,cuts,frames⟩,mixed⟩
  have shrink {r : ℝ} (le : r≤M) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  apply count F geo B two
  by_cases some : ∃ (G : Poly K 9) (w : Vec ℝ 9), quotientFrame F A G w ∧ let σ := Tuple.sort w
      w (σ 0)+2*w (σ 5)≤1 ∧ 1<w (σ 0)+2*w (σ 6) ∧
      Submodule.span K (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G))≤elevenThreeHeavySpan K σ
  · obtain ⟨Q,forms,_,gen,_,_⟩ := (show singleLineRankOneModel 5 F from model)
    exact Or.inl ⟨cod,genericallyFiniteNormal_effective geo.1 Q forms gen,upper.le,shrink (le_max_left ..),some⟩
  exact Or.inr ⟨⟨⟨⟨cod,model,lower,upper,shrink (le_max_right ..),four⟩,five,cuts,frames⟩,mixed⟩,
    fun G w fr light heavy mask ↦ some ⟨G,w,fr,light,heavy,mask⟩⟩

end DimensionGrowth
