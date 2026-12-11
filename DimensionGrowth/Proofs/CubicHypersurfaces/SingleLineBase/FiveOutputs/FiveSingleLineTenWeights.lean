/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteFourHeavy
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SmallSingularSpaceCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFinitePolarLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! In ten original coordinates, four heavy quotient directions admit
the full count through B^(6/11). Above that height their codimension-five
singular space must have infinitely many projective directions of low polar rank. -/
public noncomputable section
open Module
namespace DimensionGrowth

/-- The original ten-coordinate height interval after counting small
codimension-four singular spaces. -/
@[expose] def fiveSingleLineTenRemaining (K : Type) [Field K] [NumberField K]
  (D M : ℝ) : Family K 10 :=
  fun F B ↦ singularCodim F 3 ∧ singleLineRankOneModel 5 F ∧
    B^(1/4:ℝ)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
    ¬smallSingularFourSpace F (D*B^2)

@[expose] def fiveSingleLineTenWeightedRemaining (K : Type) [Field K] [NumberField K]
  (A D M : ℝ) : Family K 10 :=
  fun F B ↦ fiveSingleLineTenRemaining K D M F B ∧
    ∀ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w → 1<w (Tuple.sort w 0)+2*w
      (Tuple.sort w 5) →
      B^(6/11:ℝ)<coeffHeight F ∧ ∃ S : Submodule K (Vec K 10),finrank K S=5 ∧
        (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*(coeffHeight F)^(11/6:ℝ) ∧ ¬finiteProjectiveLowPolars F S

/-- The four-heavy ten-coordinate frames have an unconditional lower
height interval and a geometric obstruction at all remaining heights. -/
theorem fiveSingleLineFinite_ten_iff_weightedRemaining (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 10 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 10 (fiveSingleLineTenWeightedRemaining K A D M) :=
        by
  constructor
  · rintro ⟨M,unit,count⟩ A _ D _
    refine ⟨M,unit,count.monoFamily ?_⟩
    rintro F B _ ⟨⟨c,p,l,h,fr,_⟩,_⟩
    exact ⟨c,p,by simpa only [Nat.reduceSub, Nat.cast_one] using l,h,fr⟩
  intro other
  obtain ⟨A,ao,_⟩ := quotientMonomials K 10 9
  obtain ⟨D,do',space⟩ := fiveSingleLineFinite_fourHeavySpaces K 10 A ao.le
  obtain ⟨T,_,five⟩ := fiveSingleLineFinite_singularSpaceProjective K 10 5 (by decide)
    (by decide) D do'
  obtain ⟨U,_,finite⟩ := finiteProjectiveLowPolars_projective K 10 5 (by decide) D do'
  obtain ⟨M,mo,rest⟩ := other A ao.le D do'
  apply (fiveSingleLineRankOneMiddle_iff_halfSpaces K 10 (by decide) D do').mpr
  let L := max M (max T U)
  refine ⟨L,mo.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (five.union (finite.union rest)) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨cod,model,lo,hi,free,largeFour⟩
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have shrink {r : ℝ} (le : r≤L) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le bp.le)⟩
  have four : ¬smallSingularFourSpace F (D*B^2) := by convert largeFour using 2 <;> norm_num
  have budget {h a d : ℝ} (height : coeffHeight F≤B^h) (pos : 0≤a) (exp : h*a≤d) :
      D*(coeffHeight F)^a≤D*B^d := by
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans do')
    calc _ ≤ (B^h)^a := Real.rpow_le_rpow (Height.mulHeight_pos _).le height pos
         _ ≤ _ := by rw [←Real.rpow_mul bp.le];exact Real.rpow_le_rpow_of_exponent_le one exp
  have coeff : coeffHeight F≤B := hi.le.trans ((Real.rpow_le_rpow_of_exponent_le one
    (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one _))
  obtain ⟨N,form,base,gen,fib,_⟩ := (show singleLineRankOneModel 5 F from model)
  have eff : effective F=9 := genericallyFiniteNormal_effective geo.1 N form gen
  apply count F geo B two
  by_cases small : ∃ S : Submodule K (Vec K 10),finrank K S=5 ∧
    (S:Set _)⊆singularCone F ∧ planeHeight S≤D*B
  · obtain ⟨S,r,sg,ht⟩ := small
    exact Or.inl ⟨⟨N,form,base,gen,fib⟩,coeff,shrink ((le_max_left ..).trans (le_max_right ..)),
      S,by omega,sg,by convert ht using 2 <;> norm_num⟩
  right
  by_cases cuts : ∃ S : Submodule K (Vec K 10),finrank K S=5 ∧ (S:Set _)⊆singularCone F ∧
      planeHeight S≤D*B^(3:ℝ) ∧ finiteProjectiveLowPolars F S
  · obtain ⟨S,r,sg,ht,fin⟩ := cuts
    exact Or.inl ⟨shrink ((le_max_right ..).trans (le_max_right ..)),S,by omega,sg,
      by convert ht using 2 <;> norm_num,fin⟩
  refine Or.inr ⟨⟨cod,model,by simpa only [Nat.reduceSub, Nat.cast_one] using lo,hi,shrink
    (le_max_left ..),four⟩,?_⟩
  intro G w frame heavy
  rcases space geo eff frame heavy with ⟨S,dim,sg,ht⟩|⟨S,dim,sg,ht⟩
  · have cap := budget (a:=4/3) (d:=2) hi.le (by norm_num) (by norm_num)
    exact (four ⟨S,dim,sg,ht.trans (by simpa only [Real.rpow_two] using cap)⟩).elim
  have r : finrank K S=5 := by omega
  refine ⟨lt_of_not_ge (fun low ↦ ?_),S,r,sg,ht,fun fin ↦ ?_⟩
  · have cap := budget (a:=11/6) (d:=1) low (by norm_num) (by norm_num)
    exact small ⟨S,r,sg,ht.trans (by simpa only [Real.rpow_one] using cap)⟩
  · exact cuts ⟨S,r,sg,ht.trans (budget hi.le (by norm_num) (by norm_num)),fin⟩

end DimensionGrowth
