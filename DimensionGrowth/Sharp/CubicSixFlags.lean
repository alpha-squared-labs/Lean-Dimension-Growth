/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalRankSixCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalHyperplanePoints
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SectionSurfacePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionPlanePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMaximalSpaces

public import DimensionGrowth.Sharp.LongNormalPair
public import DimensionGrowth.Sharp.SmallNormalPair
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumSurfaceFlags
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentFourfoldBases
import Mathlib.Tactic

/-! Two initial parent counts at the sixfold cutoff. Adapted from
AbnormalRankSixPoints. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
namespace SharpSections

theorem twoParents (K : Type) [Field K] [NumberField K] : abnormalInitialEstimate K 7 2 6 0 := by
  intro A hA
  let θ : ℝ := 1/100
  have hθ : 0 < θ := by norm_num [θ]
  obtain ⟨e,he,small⟩ := smallPairPoints K hA
  obtain ⟨l,hl,short⟩ := normalCubic_shortCodimThreePoints cubicSurfaces_proved K 4 (A:=1) le_rfl
  obtain ⟨a,ha,zeros⟩ := normalCubic_codimTwoPointCount K 5
  obtain ⟨b,hb,number⟩ := longPairCount K
  obtain ⟨c,hc,nonlinear⟩ := sectionOffLinearComponents_height_count K 4 θ hθ
    (cubicSection_componentEstimates hθ (cubicFourfolds_proved K 7 θ hθ))
  obtain ⟨g,hg,linear⟩ := remainingSectionLinearPoints K 8 4
  refine ⟨e+l+a+b*A^(69/10:ℝ)*(c+g),by positivity,?_⟩
  intro F B geo normal eff hB
  let G := geometric F
  have unit : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le unit
  obtain ⟨s,hs,hcod⟩ := cubic_singularCodim_exists geo
  have nc : s ≠ 1 := fun eq ↦ normal (eq ▸ hcod)
  obtain ⟨v,dim,eq⟩ := hcod
  have sing : dimAtMost (singularCone G) 5 := Or.inr ⟨v,dim,by omega⟩
  have rank : 4 ≤ effective G := by rw [show effective G = effective F from effective_baseChange (E := Alg K) F]; omega
  let R := A*B^(2/7:ℝ)
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow unit (by norm_num))
  let family := {U : Submodule K (Vec K 8) | finrank K U = 6 ∧ planeHeight U ≤ R ∧ ¬normalInitialSection F U 6 ∧ R^(1/10:ℝ) ≤ relMinimum (coordinateAnnihilator U) 1 ∧
    ∃ z ∈ baseSpace U, eval z G ≠ 0}
  have bounded : CardBound family (b*R^(69/10:ℝ)) := (number F geo.1 geo.2.ne_zero sing R hR).subset
    fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  let parts (U : family) := atHeight {p ∈ hypersurface F | p.rep ∈ U.val ∧ p ∉ shortLinearComponentPoints F 4 B} B
  have each (U : family) : CardBound (parts U) ((c+g)*B^(4+θ)) := by
    let V := baseSpace U.val
    have rk : finrank (Alg K) V = 6 := (baseSpace_finrank U.val).trans U.property.1
    have proper := U.property.2.2.2.2
    have hi := nonlinear G V (geo.1.map _) rk proper B hB
    have lo := (linear G V (geo.1.map _) rk proper B unit).weaken
      (show g*B^4 ≤ g*B^(4+θ) by rw [← Real.rpow_ofNat B 4]; gcongr; linarith)
    rw [add_mul]
    apply (hi.union lo).subset
    rintro p ⟨⟨pF,inU,miss⟩,height⟩
    let x := extendVec (algebraMap K (Alg K)) p.rep
    have inV : x ∈ V := Submodule.subset_span ⟨_,inU,rfl⟩
    have onF : eval x G = 0 := (MvPolynomial.map_eval _ p.rep F).symm.trans
      ((congrArg (algebraMap K (Alg K)) (show eval p.rep F = 0 from pF)).trans (map_zero _))
    by_cases onW : ∃ W ∈ sectionLinearComponents G V 4, x ∈ W
    · obtain ⟨W,hW,member⟩ := onW
      refine Or.inr ⟨⟨W,hW,?_,member⟩,height⟩
      rcases geometricSpace_rationalPart (t := 4) W hW.1 with low | ⟨full,base⟩
      · exact Or.inl low
      · exact Or.inr (lt_of_not_ge fun cap ↦ miss ⟨rationalPart W,full,cap,base.symm ▸ hW.2.2,member⟩)
    · exact Or.inl ⟨⟨inV,onF,fun W h mem ↦ onW ⟨W,h,mem⟩⟩,height⟩
  have counted := cardBound_of_set_cover bounded (⋃ U, parts U) parts (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity) each
  have cost : b*R^(69/10:ℝ)*((c+g)*B^(4+θ)) ≤ b*A^(69/10:ℝ)*(c+g)*B^6 := by
    rw [←Real.rpow_ofNat B 6,show R = _ from rfl,Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pos.le _),
      ← Real.rpow_mul pos.le]
    calc
      _ = (b*A^(69/10:ℝ)*(c+g))*B^((2/7)*(69/10:ℝ)+(4+θ)) := by
        rw [Real.rpow_add pos ((2/7)*(69/10:ℝ)) (4+θ)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by dsimp [θ]; linarith)) (by positivity)
  have zeroParts := zeros G (geo.1.map _) geo.2 rank sing B unit
  have spaces := short F geo (by omega) sing B unit
  rw [one_mul] at spaces
  have tiny := small F geo normal eff B hB
  rw [show ((7:ℕ):ℝ)-1+0=6 by norm_num,Real.rpow_ofNat B 6,add_mul,add_mul,add_mul]
  apply (((tiny.union spaces).union zeroParts).union (counted.weaken cost)).subset
  rintro p ⟨hp,U,rk,cap,inside,bad⟩
  by_cases miss : p ∈ shortLinearComponentPoints F 4 B
  · exact Or.inl (Or.inl (Or.inr ⟨miss,hp.2⟩))
  by_cases big : R^(1/10:ℝ) ≤ relMinimum (coordinateAnnihilator U) 1
  case neg => exact Or.inl (Or.inl (Or.inl ⟨hp,U,rk,inside,le_of_not_ge big⟩))
  by_cases proper : ∃ z ∈ baseSpace U, eval z G ≠ 0
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨U,rk,by simpa only [R,Nat.cast_ofNat] using cap,bad,big,proper⟩,
      ⟨hp.1,inside,miss⟩,hp.2⟩)
  · exact Or.inl (Or.inr ⟨⟨baseSpace U,⟨(baseSpace_finrank U).trans rk,by simpa using proper⟩,
      Submodule.subset_span ⟨_,inside,rfl⟩⟩,hp.2⟩)

end SharpSections

def Claim.cubicSixFlags : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], regularMinimumExceptionCount K 1 0

theorem Result.cubicSixFlags : Claim.cubicSixFlags := by
  intro K _ _
  exact SharpSections.flags latticeMinima K 1 (SharpSections.twoParents K)
    (SharpSections.parents K 5 (by decide) (Result.cubicFivefold K))

end DimensionGrowth
