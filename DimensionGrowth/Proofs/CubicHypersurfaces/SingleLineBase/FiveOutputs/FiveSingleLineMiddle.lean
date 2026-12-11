/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineRadicalReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.FiniteNormalSectionHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineSevenHessianWidth
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineQuotientCount
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineEightHessianWidth
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! Short vertices, coefficient truncation, and the width bounds on the
nine-dimensional quotient localize `Claim.fiveOutputsOneLine` to three ambient dimensions. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The finite-image-fibre branch of `Claim.fiveOutputsOneLine` that is also covered by
`Claim.singleLineSmallFibers`. -/
@[expose] def fiveSingleLineFiniteLevels {K : Type} [Field K] {n : ℕ} (F : Poly K n) : Prop :=
  geomNormal F 4 5 (fun Q ↦ singleLine Q.base ∧ Q.genericallyFinite ∧ ∀ y≠0,
    affineDim (Q.fiber y)≤1)

/-- Only original heights enter the middle ranges. The denominator is
four when the geometric Hessian has rank at least eight, and nine halves
when a rank-seven witness is available. -/
@[expose] def fiveSingleLineMiddleCount (K : Type) [Field K] [NumberField K] (n : ℕ)
    (P : Poly K n → Prop) (denom : ℝ) : Prop :=
  ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ P F ∧
    B^(((n-9:ℕ):ℝ)/denom) < coeffHeight F ∧ coeffHeight F < B^(19/25:ℝ) ∧ shortFree F (M*B))

private theorem singleLine_allHeights (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K]
    (boxes : ∀ n,10≤n → ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      (singularCodim F 3 ∧ geomNormal F 4 5 (fun Q ↦ singleLine Q.base)) ∧ shortFree F (M*B)))
    (n : ℕ) : withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 5 (fun Q ↦
      singleLine Q.base)) := by
  let cond (Q : NormalForms (Alg K) 4 5) := singleLine Q.base
  let P (G : Poly K 9) := (effective G=9 ∧ geomNormal G 4 5 cond) ∧ singularCodim G 3
  let family (s : ℕ) (F : Poly K s) := ∃ G : Poly K 9, P G ∧ presents F (fun x ↦ eval x G)
  have transfer {s} (F : Poly K s) (geo : geoForm 3 F) :
      (singularCodim F 3 ∧ geomNormal F 4 5 cond) ↔ family s F := by
    constructor
    · rintro ⟨cod,shape⟩
      obtain ⟨Q,model,line⟩ := shape
      have eff := fiveSingleLine_effective geo cod Q model line
      obtain ⟨G,hG,L,onto,values⟩ := (geomNormal_effectivePresentation cond F).mp ⟨eff,Q,model,line⟩
      exact ⟨G,⟨hG,((surjectiveQuotient_singularGeometry L onto geo values).1 3).mp
        cod⟩,L,onto,values⟩
    · rintro ⟨G,⟨hG,cod⟩,L,onto,values⟩
      exact ⟨((surjectiveQuotient_singularGeometry L onto geo values).1 3).mpr cod,
        ((geomNormal_effectivePresentation cond F).mpr ⟨G,hG,L,onto,values⟩).2⟩
  by_cases fit : 9≤n
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le fit
    have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε ep ↦
      cubicEstimate_of_variety (d:=7) (seven K 8 ε ep)
    have step (s) (large : 10≤s) : ∃ M>(0:ℝ),withEpsilon K s
      (fun F B ↦ family s F ∧ shortFree F (M*B)) := by
      obtain ⟨M,one,count⟩ := boxes s large
      exact ⟨M,zero_lt_one.trans_le one,count.monoFamily fun F _ geo h ↦
        ⟨(transfer F geo).mpr h.1,h.2⟩⟩
    have all := fixedFamilyInduction K 9 0 P (by decide) (base.monoFamily (fun _ _ _ _ ↦ trivial))
      (fun j _ ↦ step _ (by omega)) a (Nat.zero_le _)
    exact all.monoFamily fun F _ geo h ↦ (transfer F geo).mp h
  intro ε _
  refine ⟨1,one_pos,?_⟩
  rintro F geo B two ⟨cod,Q,model,line⟩
  have rank := fiveSingleLine_effective geo cod Q model line
  have vars := effective_le_variables F
  omega

/-- In ten original variables, a short vertex is already covered by the
sevenfold theorem. Both endpoints of the resulting height ranges are included. -/
theorem fiveSingleLine_ten_lowOrHigh_of_seven (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] : withEpsilon K 10 (fun F B ↦
      singularCodim F 3 ∧ geomNormal F 4 5 (fun Q ↦ singleLine Q.base) ∧
      (coeffHeight F≤B^(2/9:ℝ) ∨ B^(19/25:ℝ)≤coeffHeight F)) := by
  obtain ⟨M,one,count⟩ := nineEffective_sevenHessian_shortFree_atHeight K 10 (by decide) (by decide)
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (d:=7)
    (seven K 8 ε ep)
  have short := cubicCount_of_shortVertexLine 9 (by decide) base M (zero_lt_one.trans_le one)
  apply ((strongCoefficientCutoff_proved K 10).union (short.union count)).monoFamily
  rintro F B geo ⟨cod,⟨Q,model,line⟩,low|high⟩
  · by_cases free : shortFree F (M*B)
    · have sevenRank : ∃ x,7≤(hessian (geometric F) x).rank := by
        by_cases gen : Q.genericallyFinite
        · obtain ⟨x,_,hr⟩ := Q.genericallyFinite_sectionHessian (geo.1.map _) model gen 0
          exact ⟨x,(by decide : 7≤2*4).trans hr⟩
        exact fiveSingleLineRadicalModel_sevenHessian (geo.1.map _)
          (fiveSingleLine_radicalModel cod Q model line gen)
      exact Or.inr (Or.inr ⟨fiveSingleLine_effective geo cod Q model line,sevenRank,by convert
        low using 1 <;> norm_num,free⟩)
    · exact Or.inr (Or.inl free)
  · exact Or.inl ⟨by decide,high⟩

/-- The two remaining estimates imply the original statement at all
heights. The conic count covers every nonzero surface fibre before the
split between generically finite systems and the radical normal form. -/
theorem fiveOutputsOneLine_iff_middle_of_counts (seven : Claim.cubicSevenfolds)
    (conics : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),withEpsilon K n
      (fun F _ ↦ geomNormal F 4 5 (fun Q ↦ Q.vanishesOnPlaneConic 1))) :
    Claim.fiveOutputsOneLine ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),10≤n → n≤12 →
      fiveSingleLineMiddleCount K n fiveSingleLineFiniteLevels 4 ∧
      fiveSingleLineMiddleCount K n (fun F ↦ fiveSingleLineRadicalModel (geometric F)) (9/2) := by
  constructor
  · intro all K _ _ n _ _
    constructor
    · refine ⟨1,le_rfl,(all K n).monoFamily ?_⟩
      rintro F B _ ⟨cod,⟨Q,model,line,_⟩,_⟩
      exact ⟨cod,Q,model,line⟩
    · exact ⟨1,le_rfl,(all K n).monoFamily fun _ _ _ h ↦
      ⟨h.1,fiveSingleLineRadicalModel_singleLine h.2.1⟩⟩
  intro middle K _ _ n
  apply singleLine_allHeights seven K _ n
  intro s lo
  by_cases hi : s≤12
  · obtain ⟨⟨D,_,finiteMiddle⟩,⟨R,_,radicalMiddle⟩⟩ := middle K s lo hi
    obtain ⟨A,oneA,radicalLow⟩ := nineEffective_sevenHessian_shortFree_atHeight K s lo hi
    obtain ⟨H,_,finiteLow⟩ := nineEffective_eightHessian_shortFree_atHeight K s lo hi
    let M := max (max A H) (max D R)
    have aM : A≤M := (le_max_left ..).trans (le_max_left ..)
    have hM : H≤M := (le_max_right ..).trans (le_max_left ..)
    have dM : D≤M := (le_max_left ..).trans (le_max_right ..)
    have rM : R≤M := (le_max_right ..).trans (le_max_right ..)
    refine ⟨M,oneA.trans aM,fun ε ep ↦ ?_⟩
    have surface := fiveOutputs_surfaceFibre_of_conics K s (conics K s)
    obtain ⟨C,pos,count⟩ := ((strongCoefficientCutoff_proved K s).union
      (surface.union ((finiteLow.union finiteMiddle).union (radicalLow.union radicalMiddle)))) ε ep
    refine ⟨C,pos,?_⟩
    rintro F geo B two ⟨⟨cod,Q,model,line⟩,free⟩
    have shrink {W : ℝ} (le : W≤M) : shortFree F (W*B) := fun v hv ↦ free v
      ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
    apply count F geo B two
    by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
    · exact Or.inl ⟨by omega,high⟩
    right
    by_cases level : ∃ y≠0, 2≤affineDim (Q.fiber y)
    · exact Or.inl ⟨Q,model,level⟩
    right
    have rank := fiveSingleLine_effective geo cod Q model line
    by_cases gen : Q.genericallyFinite
    · left
      by_cases low : coeffHeight F≤B^(((s-9:ℕ):ℝ)/4)
      · obtain ⟨x,_,hr⟩ := Q.genericallyFinite_sectionHessian (geo.1.map _) model gen 0
        exact Or.inl ⟨rank,⟨x,hr⟩,low,shrink hM⟩
      have fibres (y) (ny : y≠0) : affineDim (Q.fiber y)≤1 :=
        ENat.WithBot.lt_add_one_iff.mp (lt_of_not_ge (fun dim ↦ level ⟨y,ny,dim⟩))
      exact Or.inr ⟨cod,⟨Q,model,line,gen,fibres⟩,lt_of_not_ge low,lt_of_not_ge high,shrink dM⟩
    right
    have radical := fiveSingleLine_radicalModel cod Q model line gen
    by_cases low : coeffHeight F≤B^(((s-9:ℕ):ℝ)/(9/2))
    · exact Or.inl ⟨rank,fiveSingleLineRadicalModel_sevenHessian
      (geo.1.map _) radical,low,shrink aM⟩
    exact Or.inr ⟨cod,radical,lt_of_not_ge low,lt_of_not_ge high,shrink rM⟩
  obtain ⟨A,one,count⟩ := nineVariable_largeAmbient_shortFree boxesAndGrid_proved K s (by omega)
  refine ⟨A,one,((strongCoefficientCutoff_proved K s).union count).monoFamily ?_⟩
  rintro F B geo ⟨⟨cod,Q,model,line⟩,free⟩
  by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  exact Or.inr ⟨fiveSingleLine_effective geo cod Q model line,le_of_not_ge high,free⟩

end DimensionGrowth
