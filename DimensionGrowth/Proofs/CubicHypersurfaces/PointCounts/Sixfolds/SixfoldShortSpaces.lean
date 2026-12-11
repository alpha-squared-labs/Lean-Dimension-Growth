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

/-! Reduction of the sixfold argument of the short-section counts for cubic fivefolds and sixfolds
to parentless spaces. The large-minimum estimate applies to all candidates. Among the small ones
two distinct members in a parent force that parent to be short. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Include only spaces meeting the open at an actual point still to be
counted. H is the lower endpoint of the original Plücker-height shell. -/
def sixfoldSpaceShell {K : Type} [Field K] [NumberField K] (F : Poly K 8)
    (G : Poly (Alg K) 8) (B R H : ℝ) : Set (Submodule K (Vec K 8)) :=
  {W | finrank K W = 4 ∧ H ≤ planeHeight W ∧ planeHeight W ≤ 2*H ∧
    (∀ z ∈ W, eval z F = 0) ∧ ∃ p ∈ atHeight (hypersurface F) B, p.rep ∈ W ∧
      eval (extendVec (algebraMap K (Alg K)) p.rep) G ≠ 0 ∧ p ∉ shortLinearComponentPoints F 4 R}

/-- The count for the remaining short-space candidates without a parent. The exceptional equation is
chosen once per cubic. A parent here can be defined over the algebraic
closure even though the candidate itself must be rational. -/
def sixfoldParentlessCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ (M : ℕ) (a : ℝ), 0 < a ∧ ∀ (F : Poly K 8), geoForm 3 F → ¬singularCodim F 1 →
      6 ≤ effective F → ∃ (r : ℕ) (G : Poly (Alg K) 8), 0 < r ∧ r ≤ M ∧ G.IsHomogeneous r ∧ ¬geometric F ∣ G ∧
      (∀ x, eval x (geometric F) = 0 → eval x G ≠ 0 →
        (cubicCodimThreeThrough (geometric F) x).Finite ∧ (cubicCodimThreeThrough (geometric F) x).ncard ≤ 6) ∧
      ∀ H ≥ (1:ℝ), CardBound {W : Submodule K (Vec K 8) | finrank K W = 4 ∧ planeHeight W ≤ 2*H ∧
        (∀ x ∈ W, eval x F = 0) ∧ relMinimum W 4 ≤ H^(2/3:ℝ) ∧
        (∃ x ∈ W, eval (extendVec (algebraMap K (Alg K)) x) G ≠ 0) ∧
        ¬∃ P : Submodule (Alg K) (Vec (Alg K) 8), finrank (Alg K) P = 5 ∧
          (∀ x ∈ P, eval x (geometric F) = 0) ∧ baseSpace W ≤ P} (a*H^(9/2:ℝ))

theorem sixfold_regularShortSpaces_of_points (five : Claim.cubicFivefolds) (flags : Claim.shortFlags)
    (surfaces : Claim.cubicSurfaces) (pointBounds : SixfoldWeakPointBounds) (remaining : sixfoldParentlessCount)
    (K : Type) [Field K] [NumberField K] :
    withEpsilon K 8 (fun F _ ↦ ¬singularCodim F 1 ∧ 6 ≤ effective F) := by
  intro η hη
  obtain ⟨A,c,hA,hc,rest⟩ := shortFlags_outsideContained flags K (n := 8) (Or.inr rfl) hη (fun _ ↦ five K)
  obtain ⟨M,a,ha,geometry⟩ := remaining K
  obtain ⟨b,hb,witness⟩ := sixfold_isolatedSmallMinimum_of_points pointBounds K M
  obtain ⟨l,hl,long⟩ := sixfold_largeFourthMinimum_of_points pointBounds K
  obtain ⟨C,hC,isolated⟩ := sixfold_smallParent_isolated K hA
  obtain ⟨u,hu,short⟩ := normalCubic_shortCodimThreePoints surfaces K 4 hC
  obtain ⟨e,he,cut⟩ := properCubicSection_height_count K 5 M
  obtain ⟨s,hs,sum⟩ := sixfold_candidateHeightSum K hA
  refine ⟨((c+e)+u)+s*((a+b)+l),by positivity,?_⟩
  intro F geo B hB branch
  obtain ⟨normal,rank⟩ := branch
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
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow unit hη.le)) (by positivity)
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
  have power : B^(5+1:ℕ) ≤ B^(6+η) := by rw [← Real.rpow_natCast]; gcongr; norm_num; exact hη.le
  have boundary := (cut (geometric F) G r (geo.1.map _) geo.2 hom hr deg proper B unit).weaken
    (mul_le_mul_of_nonneg_left power he.le)
  have low := (short F geo (by omega) sing B unit).weaken (mul_le_mul_of_nonneg_left power hu.le)
  have outside := rest F B geo normal rank hB
  simp only [Nat.cast_ofNat] at outside ⊢
  rw [show ((8:ℝ)-4)/(8-1) = 4/7 by norm_num,show (8:ℝ)-2 = 6 by norm_num] at outside
  have total := ((outside.union boundary).union low).union counted
  apply (total.subset ?_).weaken (by norm_num; ring_nf; rfl)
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

theorem sixfold_regularShortSpaces (five : Claim.cubicFivefolds) (flags : Claim.shortFlags)
    (surfaces : Claim.cubicSurfaces) (pub : Claim.publishedCounting) (remaining : sixfoldParentlessCount)
    (K : Type) [Field K] [NumberField K] :
    withEpsilon K 8 (fun F _ ↦ ¬singularCodim F 1 ∧ 6 ≤ effective F) :=
  sixfold_regularShortSpaces_of_points five flags surfaces (sixfoldWeakPointBounds_of_published pub) remaining K

theorem cubicSixfolds_of_weakPoints_and_spaces (five : Claim.cubicFivefolds) (flags : Claim.shortFlags)
    (surfaces : Claim.cubicSurfaces) (pointBounds : SixfoldWeakPointBounds) (nonnormal : Claim.nonnormalOrPlaneCubicBase)
    (cones : Claim.threefoldBase) (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (remaining : sixfoldParentlessCount) : Claim.cubicSixfolds := by
  intro K _ _ N η hη
  have all : withEpsilon K 8 (fun _ _ ↦ True) := by
    apply ((nonnormal K 8).union ((cones K 8).union (sixfold_regularShortSpaces_of_points five flags surfaces pointBounds remaining K))).monoFamily
    intro F _ _ _
    by_cases bad : singularCodim F 1
    · exact Or.inl ⟨by decide,Or.inl bad⟩
    by_cases low : effective F ≤ 5
    · exact Or.inr (Or.inl ⟨by decide,low⟩)
    · exact Or.inr (Or.inr ⟨bad,by omega⟩)
  obtain ⟨a,ha,hyper⟩ := all η hη
  obtain ⟨c,hc,estimate⟩ := projectiveBound_of_projection proj desc K N 6 3 (by decide) η hη
    ⟨a,ha,fun F geo B hB ↦ by simpa only [Nat.cast_ofNat,show (8:ℝ)-2 = 6 by norm_num] using hyper F geo B hB trivial⟩
  exact ⟨c,hc,fun I _ hp hd eq ↦ eq ▸ estimate I hp (eq ▸ hd)⟩

theorem cubicSixfolds_of_parentlessCount (five : Claim.cubicFivefolds) (flags : Claim.shortFlags)
    (surfaces : Claim.cubicSurfaces) (pub : Claim.publishedCounting) (nonnormal : Claim.nonnormalOrPlaneCubicBase)
    (cones : Claim.threefoldBase) (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (remaining : sixfoldParentlessCount) : Claim.cubicSixfolds :=
  cubicSixfolds_of_weakPoints_and_spaces five flags surfaces (sixfoldWeakPointBounds_of_published pub) nonnormal cones desc proj remaining

end DimensionGrowth
