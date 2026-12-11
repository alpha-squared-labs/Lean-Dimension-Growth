/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightThreeRowOriginal
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourTwoHeavyMiddle
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.GeometricNormalFlagModels
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalHeightAlternatives
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective

/-! A transverse rank-one flag in the three-row range supplies a small
singular space over the original field. Rank three is counted by its
descended radical and the two-direction polar estimate. -/
public noncomputable section
open Module
namespace DimensionGrowth

theorem threeRow_rankOne_smallSpace (K : Type) [Field K] [NumberField K] (D : ℝ) (_du : 1≤D) :
    ∃ T≥(1:ℝ),∀ (F : Poly K 10) (W : Submodule K (Vec K 10)) (A H : Submodule (Alg K) (Vec (Alg K) 10))
      (B : ℝ),geoForm 3 F → singularCodim F 3 → 2≤B → coeffHeight F≤B^(19/25:ℝ) →
      finrank K W+3=10 → planeHeight W≤D*(coeffHeight F)^(14/19:ℝ) →
      normalFlag (geometric F) A (baseSpace W) H 1 → smallSingularFourSpace F (T*B) := by
  obtain ⟨c,cp,bound⟩ := geometricTransverse_overClosure K 10
  let T := max 1 (c*D)
  refine ⟨T,le_max_left ..,?_⟩
  intro F W A H B geo cod two low dim small flag
  let U := planeFieldPoints K A
  have span : planeFieldPoints K (baseSpace W)=W := planeFieldPoints_extension (L:=Alg K) W
  have desc : baseSpace U=A := normalFlag_radical_descends geo.1 flag (by rw [span])
  have rd : finrank K U+1=finrank K W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,r⟩ := flag
    rwa [←desc,baseSpace_finrank,baseSpace_finrank] at r
  have sing := (normalFlag_descendedRadical geo.1 cod U (desc.symm ▸ flag) (by rwa [baseSpace_finrank])).2
  have hp : 0<coeffHeight F := Height.mulHeight_pos _
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have raw := bound F A (baseSpace W) H 1 geo.1 geo.irreducible.ne_zero flag
  rw [←desc,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace] at raw
  norm_num only [Nat.cast_one] at raw
  refine ⟨U,by omega,sing,?_⟩
  calc planeHeight U ≤ planeHeight U*(geometricPlaneHeight K H)^(1/2:ℝ) := le_mul_of_one_le_right
          (Height.mulHeight_pos _).le (Real.one_le_rpow (geometricPlaneHeight_one_le H) (by norm_num))
       _ ≤ c*(coeffHeight F)^(1/2:ℝ)*planeHeight W := raw
       _ ≤ c*(coeffHeight F)^(1/2:ℝ)*(D*(coeffHeight F)^(14/19:ℝ)) :=
          mul_le_mul_of_nonneg_left small (mul_nonneg cp.le (Real.rpow_nonneg hp.le _))
       _ = c*D*(coeffHeight F)^(1/2+14/19:ℝ) := by rw [Real.rpow_add hp];ring
       _ ≤ T*(B^(19/25:ℝ))^(1/2+14/19:ℝ) := mul_le_mul (le_max_right ..) (Real.rpow_le_rpow hp.le low (by norm_num))
          (Real.rpow_nonneg hp.le _) (zero_le_one.trans (le_max_left ..))
       _ ≤ T*B := by
          rw [←Real.rpow_mul bp.le]
          exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ)*(1/2+14/19)≤1)).trans_eq
            (Real.rpow_one _)) (zero_le_one.trans (le_max_left ..))

/-- The only transverse rank still needed in the indicated two-heavy range. -/
@[expose] def singleLineFourThreeRowRemaining (K : Type) [Field K] [NumberField K] (J T D M : ℝ) : Family K 10 :=
  fun F B ↦ singleLineFourTwoHeavyRemaining K J T D M F B ∧ ¬smallRankThreeFlag D F ∧
    ∀ (G : Poly K 8) (w : Vec ℝ 8),quotientFrame F T G w → let σ := Tuple.sort w; let u := w ∘ σ
    u 0+2*u 4≤1 → 2*u 1+u 5≤1 → 2*u 1+u 6≤1 → u 5≤1/2 → u 0+u 2+u 6≤1 →
    50/19<∑ i ∈ Finset.univ.erase (σ 7),w i →
    ∃ (W : Submodule K (Vec K 10)) (A H : Submodule (Alg K) (Vec (Alg K) 10)),
      finrank K W+3=10 ∧ planeHeight W≤D*(coeffHeight F)^(14/19:ℝ) ∧ normalFlag (geometric F) A (baseSpace W) H 2

theorem singleLineFourTen_iff_threeRowMiddle (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (J : ℝ) (hJ : 1≤J) : singleLineFourTenCount K ↔
    ∀ T≥(1:ℝ),∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 10 (singleLineFourThreeRowRemaining K J T D M) := by
  rw [singleLineFourTen_iff_twoHeavyMiddle seven K J hJ]
  constructor
  · intro done T tu D du
    obtain ⟨M,mu,points⟩ := done T tu D du
    exact ⟨M,mu,points.monoFamily fun _ _ _ h ↦ h.1⟩
  intro next T tu D du
  obtain ⟨C,cu,flagBound⟩ := eightWeight_threeRowOriginal K T tu
  obtain ⟨L,lu,rankOne⟩ := threeRow_rankOne_smallSpace K C cu
  let E := max D (max C L)
  have eu : 1≤E := du.trans (le_max_left ..)
  have ce : C≤E := (le_max_left C L).trans (le_max_right ..)
  have le : L≤E := (le_max_right C L).trans (le_max_right ..)
  obtain ⟨V,_,rankThree⟩ := smallRankThreeFlag_count K E eu
  obtain ⟨R,_,singular⟩ := singleLine_smallSpaceProjective K 10 4 0 (by decide) E eu
  obtain ⟨M,mu,rest⟩ := next T tu E eu
  let N := max M (max V R)
  refine ⟨N,mu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨a,ap,count⟩ := (rankThree.union (singular.union rest)) ε ep
  refine ⟨a,ap,?_⟩
  rintro F geo B two ⟨model,lo,hi,free,norm,space,frame⟩
  have ⟨Q,qmodel,line,gen,small,_⟩ := model
  have shape : singleLineFiniteModel 4 F := ⟨Q,qmodel,line,gen,small⟩
  have rank := genericallyFiniteNormal_effective geo.1 Q qmodel gen
  have cod := singleLineSmallFibres_singularCodim (f:=4) shape
  have shrink {a : ℝ} (le : a≤N) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  apply count F geo B two
  by_cases three : smallRankThreeFlag E F
  · exact Or.inl ⟨rank,cod,hi.le,shrink ((le_max_left V R).trans (le_max_right ..)),three⟩
  right
  by_cases one : smallSingularFourSpace F (E*B)
  · have raw := Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤B) (by norm_num : (19/25:ℝ)≤1)
    exact Or.inl ⟨shape,hi.le.trans (raw.trans_eq (Real.rpow_one _)),shrink ((le_max_right V R).trans (le_max_right ..)),one⟩
  refine Or.inr ⟨⟨model,lo,hi,shrink (le_max_left ..),norm,one,frame⟩,three,?_⟩
  intro G w q σ u four five six light cross outside
  obtain ⟨W,A,H,r,dim,price,flag,pos,low⟩ := flagBound F G w geo cod q four five six light cross outside
  have r1 : r≠1 := by
    intro eq
    obtain ⟨U,ud,us,uh⟩ := rankOne F W A H B geo cod two hi.le dim price (eq ▸ flag)
    exact one ⟨U,ud,us,uh.trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  have actual := price.trans (mul_le_mul_of_nonneg_right ce (Real.rpow_nonneg (Height.mulHeight_pos _).le _))
  have r3 : r≠3 := fun eq ↦ three ⟨W,A,H,dim,actual.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le (Height.one_le_mulHeight _) (by norm_num : (14/19:ℝ)≤1)).trans_eq
    (Real.rpow_one _)) (zero_le_one.trans eu)),eq ▸ flag⟩
  exact ⟨W,A,H,dim,actual,(show r=2 by omega) ▸ flag⟩

end DimensionGrowth
