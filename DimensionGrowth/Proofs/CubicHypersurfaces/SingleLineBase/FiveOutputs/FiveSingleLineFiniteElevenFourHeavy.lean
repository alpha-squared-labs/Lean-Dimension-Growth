/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteFourHeavy
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteSquareSpace
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SmallSingularSpaceCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.CubicQuotientRectangle
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.RectangularCone
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! Arithmetic frames left in eleven original coordinates after singular
spaces of codimension four and five, and sevenfold rectangular boxes. -/
public noncomputable section
open Module
namespace DimensionGrowth

@[expose] def elevenSingularFiveSpace {K : Type} [Field K] [NumberField K] (F : Poly K 11) (H : ℝ) : Prop :=
  ∃ S : Submodule K (Vec K 11),finrank K S+5=11 ∧ (S:Set _)⊆singularCone F ∧ planeHeight S≤H

@[expose] def fiveSingleLineElevenRemaining (K : Type) [Field K] [NumberField K] (A D M : ℝ) : Family K 11 :=
  fun F B ↦ singularCodim F 3 ∧ singleLineRankOneModel 5 F ∧
    B^((2:ℝ)/4)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
    ¬smallSingularFourSpace F (D*B^(5/2:ℝ)) ∧ ¬elevenSingularFiveSpace F (D*B^(3/2:ℝ)) ∧
    ∃ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w ∧ w (Tuple.sort w 0)+2*w (Tuple.sort w 5)≤1 ∧
      ∀ v : ℝ,0≤v → v≤1 → 50/19<(∑ i,max (w i) v)-2*v

/-- The four-heavy arithmetic branch costs less than the available
codimension-five height allowance. The constants precede the equation
throughout both original-field estimates. -/
theorem fiveSingleLineFinite_eleven_iff_threeHeavy_of_fiveSpaceCount (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K]
    (five : ∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 11 (fun F B ↦ fiveSingleLineFiniteLevels F ∧
      coeffHeight F≤B ∧ shortFree F (M*B) ∧ elevenSingularFiveSpace F (D*B^(3/2:ℝ)))) :
    fiveSingleLineMiddleCount K 11 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 11 (fiveSingleLineElevenRemaining K A D M) := by
  constructor
  · rintro ⟨M,hm,all⟩ A _ D _
    exact ⟨M,hm,all.monoFamily fun _ _ _ ⟨c,m,l,h,s,_⟩ ↦ ⟨c,m,l,h,s⟩⟩
  intro remaining
  obtain ⟨A,unit,frames⟩ := quotientMonomials K 11 9
  obtain ⟨D,hD,kernels⟩ := fiveSingleLineFinite_fourHeavySpaces K 11 A unit.le
  obtain ⟨R,ro,fiveCount⟩ := five D hD
  obtain ⟨M,hm,rest⟩ := remaining A unit.le D hD
  apply (fiveSingleLineRankOneMiddle_iff_halfSpaces K 11 (by decide) D hD).mpr
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (d:=7) (seven K 8 ε ep)
  have rect := cubicQuotient_paddedRectangle rectangularCone_of_commonWidths latticeMinima K 11 7 (by decide) (by decide)
    base unit.le (by norm_num : 0≤(50/19:ℝ)) (by norm_num)
  let L := max A (max M R)
  have ma : A≤L := le_max_left ..
  have mm : M≤L := (le_max_left ..).trans (le_max_right ..)
  have mr : R≤L := (le_max_right ..).trans (le_max_right ..)
  refine ⟨L,unit.le.trans ma,fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (rect.union (fiveCount.union rest)) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨cod,model,lower,upper,free,largeFour⟩
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have shrink {a : ℝ} (le : a≤L) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le bp.le)⟩
  obtain ⟨N,form,line,gen,fibre,marked⟩ := (show singleLineRankOneModel 5 F from model)
  have eff : effective F=9 := genericallyFiniteNormal_effective geo.1 N form gen
  have levels : fiveSingleLineFiniteLevels F := ⟨N,form,line,gen,fibre⟩
  have coeff : coeffHeight F≤B := upper.le.trans ((Real.rpow_le_rpow_of_exponent_le one
    (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one B))
  obtain ⟨G,w,frame⟩ := frames F geo eff
  apply count F geo B two
  by_cases cheap : ∃ v : ℝ,0≤v ∧ v≤1 ∧ (∑ i,max (w i) v)-2*v≤50/19
  · obtain ⟨v,vp,vo,vol⟩ := cheap
    exact Or.inl ⟨upper.le,shrink ma,G,w,v,frame,vp,vo,vol⟩
  right
  by_cases small : elevenSingularFiveSpace F (D*B^(3/2:ℝ))
  · exact Or.inl ⟨levels,coeff,shrink mr,small⟩
  right
  have budget {s d : ℝ} (nonneg : 0≤s) (good : (19/25:ℝ)*s≤d) :
      D*(coeffHeight F)^s≤D*B^d := by
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
    calc _ ≤ (B^(19/25:ℝ))^s := Real.rpow_le_rpow (Height.mulHeight_pos _).le upper.le nonneg
         _ ≤ _ := by rw [←Real.rpow_mul bp.le];exact Real.rpow_le_rpow_of_exponent_le one good
  have four : ¬smallSingularFourSpace F (D*B^(5/2:ℝ)) := by
    convert largeFour using 2;norm_num
  refine ⟨cod,model,lower,upper,shrink mm,four,small,G,w,frame,?_,fun v a b ↦ lt_of_not_ge fun c ↦ cheap ⟨v,a,b,c⟩⟩
  by_contra! heavy
  rcases kernels geo eff frame heavy with ⟨S,dim,sg,ht⟩|⟨S,dim,sg,ht⟩
  · exact four ⟨S,dim,sg,ht.trans (budget (by norm_num) (by norm_num))⟩
  · exact small ⟨S,dim,sg,ht.trans (budget (by norm_num) (by norm_num))⟩

/-- The remaining five-output, eleven-coordinate middle estimate only
requires frames in which two of the last four directions may occur
together. The two original singular-space height budgets have already
been counted in the original projective box. -/
theorem fiveSingleLineFinite_eleven_iff_threeHeavy (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 11 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 11 (fiveSingleLineElevenRemaining K A D M) := by
  apply fiveSingleLineFinite_eleven_iff_threeHeavy_of_fiveSpaceCount seven K
  intro D unit
  obtain ⟨M,hm,count⟩ := fiveSingleLineFinite_singularSpaceProjective K 11 5 (by decide) (by decide) D unit
  refine ⟨M,hm,count.monoFamily ?_⟩
  rintro F B _ ⟨levels,coeff,free,S,dim,sing,price⟩
  exact ⟨levels,coeff,free,S,dim,sing,by convert price using 2;norm_num⟩

end DimensionGrowth
