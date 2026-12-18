/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldLargeMinimum
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldShortParents
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldSpaceSum
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldPlaneFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem

public import DimensionGrowth.Sharp.CubicSixFlags
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumSurfaceFlags
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldParentlessCount
import Mathlib.Tactic

/-! The existing estimates for families of contained three-spaces
permit the exact endpoint once the flag exceptions and the proper
short sections have been paid. Adapted from SixfoldShortSpaces. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem SharpSections.sixOutside (K : Type) [Field K] [NumberField K] :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K 8) (B : ℝ),
      geoForm 3 F → ¬singularCodim F 1 → 6 ≤ effective F → 2 ≤ B →
      CardBound {P ∈ atHeight (hypersurface F) B | ¬shortContainedSpace F P.rep
        (A*B^(4/7:ℝ))} (C*B^(6:ℕ)) := by
  obtain ⟨A,hA,hit⟩ := regularMinimum_originalCutoff latticeMinima K 1 _ _
    sixfoldFlag_indices.1 sixfoldFlag_indices.2 (by norm_num) sixfoldFlag_widths
  obtain ⟨c,hc,missed⟩ := Result.cubicSixFlags K
  obtain ⟨g,hg,proper⟩ := Result.cubicShortIntegral K 8 (by decide) hA
  refine ⟨A,c+g,hA,by positivity,?_⟩
  intro F B geo normal rank hB
  have bo : 1 ≤ B := by linarith
  let D := A*B^(4/7:ℝ)
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow bo (by norm_num))
  have rest := missed F B geo normal rank hB
  have sections := proper F B D geo normal (by omega) hB hd (by norm_num [D])
  rw [show (((1+6:ℕ):ℝ)+1)-2+0 = 6 by norm_num,Real.rpow_ofNat B 6] at rest
  rw [show ((8:ℕ):ℝ)-2 = 6 by norm_num,Real.rpow_ofNat B 6] at sections
  rw [add_mul]
  apply (rest.union sections).subset
  rintro p ⟨hp,miss⟩
  by_cases regular : hasRegularMinimumSections (s:=1) F p
  · exact Or.inr ⟨hp,(hit F p B geo.1 bo hp.2 regular).resolve_left miss⟩
  · exact Or.inl ⟨hp,regular⟩

def Claim.cubicRegularSix : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C > (0:ℝ), ∀ F : Poly K 8,
    geoForm 3 F → ¬singularCodim F 1 → 6 ≤ effective F → ∀ B ≥ (2:ℝ),
    CardBound (atHeight (hypersurface F) B) (C*B^6)

theorem Result.cubicRegularSix : Claim.cubicRegularSix := by
  intro K _ _
  let η : ℝ := 0
  have hη : 0 ≤ η := le_rfl
  obtain ⟨A,c,hA,hc,rest⟩ := SharpSections.sixOutside K
  have pointBounds := sixfoldWeakPointBounds_proved
  have remaining := sixfoldParentlessCount_of_points_and_fibres pointBounds sixfoldParentlessFibres
  obtain ⟨M,a,ha,geometry⟩ := remaining K
  obtain ⟨b,hb,witness⟩ := sixfold_isolatedSmallMinimum_of_points pointBounds K M
  obtain ⟨l,hl,long⟩ := sixfold_largeFourthMinimum_of_points pointBounds K
  obtain ⟨C,hC,isolated⟩ := sixfold_smallParent_isolated K hA
  obtain ⟨u,hu,short⟩ := normalCubic_shortCodimThreePoints cubicSurfaces_proved K 4 hC
  obtain ⟨e,he,cut⟩ := properCubicSection_height_count K 5 M
  obtain ⟨s,hs,sum⟩ := sixfold_candidateHeightSum K hA
  refine ⟨((c+e)+u)+s*((a+b)+l),by positivity,?_⟩
  intro F geo normal rank B hB
  obtain ⟨r,G,hr,deg,hom,proper,fibres,shells⟩ := geometry F geo normal rank
  obtain ⟨k,_,cod⟩ := cubic_singularCodim_exists geo
  have nk : k ≠ 1 := fun eq ↦ normal (eq ▸ cod)
  obtain ⟨v,dim,rel⟩ := cod
  have sing : dimAtMost (singularCone (geometric F)) 5 := Or.inr ⟨v,dim,by omega⟩
  have unit : 1 ≤ B := by linarith
  let R := A*B^(4/7:ℝ)
  let S := sixfoldSpaceShell F G B (C*B)
  have pointCount (H : ℝ) (hH : 1 ≤ H) (cap : H ≤ R) :
      CardBound (S H) (((a+b)+l)*B^η*H^(9/2:ℝ)) := by
    let small := {W ∈ S H | relMinimum W 4 ≤ H^(2/3:ℝ)}
    have detected := witness F G r geo hom hr deg fibres small (by
      rintro W ⟨⟨rk,_,_,van,p,_,inside,good,_⟩,_⟩; exact ⟨rk,van,p.rep,inside,good⟩) H hH
    have single := isolated F B H unit hH cap small (by
      rintro W ⟨⟨rk,_,size,_,p,_,inside,_,outside⟩,μ⟩; exact ⟨rk,size,μ,p,inside,outside⟩)
    have dominate := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (13/3:ℝ) ≤ 9/2)) hb.le
    have all := ((shells H hH).union (detected.weaken dominate)).union (long F geo rank H hH)
    apply (all.subset ?_).weaken
    · calc
        _ = ((a+b)+l)*H^(9/2:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow unit hη)) (by positivity)
    · intro W member
      obtain ⟨rk,_,size,van,p,_,inside,good,_⟩ := show W ∈ S H from member
      by_cases μ : relMinimum W 4 ≤ H^(2/3:ℝ)
      case neg => exact Or.inr ⟨rk,size,van,le_of_not_ge μ⟩
      by_cases parent : ∃ P : Submodule (Alg K) (Vec (Alg K) 8), finrank (Alg K) P = 5 ∧
          (∀ x ∈ P, eval x (geometric F) = 0) ∧ baseSpace W ≤ P
      · have mem : W ∈ small := ⟨member,μ⟩
        exact Or.inl (Or.inr ⟨mem,single W mem parent,μ⟩)
      · exact Or.inl (Or.inl ⟨rk,size,van,μ,⟨p.rep,inside,good⟩,parent⟩)
  have counted := sum ((a+b)+l) B η (by positivity) unit S pointCount (fun _ _ _ h ↦ ⟨h.1,h.2.1⟩)
  have boundary := cut (geometric F) G r (geo.1.map _) geo.2 hom hr deg proper B unit
  have low := short F geo (by omega) sing B unit
  have outside := rest F B geo normal rank hB
  rw [show (6:ℝ)+η = 6 by unfold η;ring, Real.rpow_ofNat B 6] at counted
  have total := ((outside.union boundary).union low).union counted
  rw [add_mul,add_mul,add_mul (c:ℝ)]
  apply total.subset
  rintro p ⟨onF,height⟩
  by_cases contained : shortContainedSpace F p.rep R
  case neg => exact Or.inl (Or.inl (Or.inl ⟨⟨onF,height⟩,contained⟩))
  obtain ⟨W,member,cap,rk,van⟩ := contained
  let x := extendVec (algebraMap K (Alg K)) p.rep
  by_cases openPt : eval x G = 0
  · have on : eval x (geometric F) = 0 := (MvPolynomial.map_eval _ p.rep F).symm.trans
      ((congrArg (algebraMap K (Alg K)) onF).trans (map_zero _))
    exact Or.inl (Or.inl (Or.inr ⟨⟨on,openPt⟩,height⟩))
  by_cases onParent : p ∈ shortLinearComponentPoints F 4 (C*B)
  · exact Or.inl (Or.inr ⟨onParent,height⟩)
  · have one : 1 ≤ planeHeight W := Height.one_le_mulHeight _
    obtain ⟨j,lj,hj⟩ := exists_nat_pow_near one (by norm_num : (1:ℝ) < 2)
    exact Or.inr ⟨⟨j,lj.trans cap,W,⟨rk,lj,by simpa only [pow_succ'] using hj.le,van,
      p,⟨onF,height⟩,member,openPt,onParent⟩,member⟩,height⟩

end DimensionGrowth
