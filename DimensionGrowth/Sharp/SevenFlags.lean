/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedHigherDegreeHypersurfaceBounds
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldParameterCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldAbnormalPointCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourParentCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourSpaceCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourSpaceFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldGeneralContact
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldInitialFlags
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldTangentCuts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.SmallCubicCones

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFixedDegreeReduction
public import DimensionGrowth.Sharp.AbnormalParents
public import DimensionGrowth.Sharp.ShortFlags
import Mathlib.Tactic

/-! Exact endpoint. Adapted from SevenfoldFixedDegreeReduction. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven

theorem abnormal (lattice : Claim.latticeMinima)
    (four : Claim.cubicFourfolds) (five : Claim.cubicFivefolds)
    (K : Type) [Field K] [NumberField K] (linear : markedEstimate K 0) :
    sevenfoldAbnormalMinimumEstimate K 0 := by
  obtain ⟨c₃,hc₃,cap₃⟩ := minimumPrefix_height lattice K 8 3 (by decide) (by decide)
  obtain ⟨c₂,hc₂,cap₂⟩ := minimumPrefix_height lattice K 8 2 (by decide) (by decide)
  obtain ⟨a,ha,three⟩ := nonlinearCount K 2 4 (by decide) (by decide) rfl hc₃ (four K _)
  obtain ⟨b,hb,two⟩ := nonlinearCount K 1 5 (by decide) (by decide) rfl hc₂ (five K _)
  obtain ⟨_,c,hc,gaussCut⟩ := sevenfoldGaussOpen_height K
  obtain ⟨_,_,frame⟩ := pointAnnihilator_orderedFrame lattice K 8
  obtain ⟨M,g,hM,hg,marked⟩ := linear
  refine ⟨M,a+b+c+g,hM,by positivity,?_⟩
  intro F B geo hB normal rank free large
  have unit : 1 ≤ B := by linarith
  obtain ⟨e,pos,v,dim,eq⟩ := cubic_singularCodim_exists geo
  have ne : e ≠ 1 := fun h ↦ normal (h ▸ (show singularCodim F e from ⟨v,dim,eq⟩))
  have sing : dimAtMost (singularCone (geometric F)) 6 := Or.inr ⟨_,dim,by omega⟩
  obtain ⟨O,_,avoid,cut⟩ := gaussCut F geo large
  have outside := cut B unit
  have wh := marked F B geo hB normal rank free large
  simp only [add_zero,Real.rpow_ofNat,add_mul] at wh ⊢
  apply ((((three F B geo sing hB).union (two F B geo sing hB)).union outside).union wh).subset
  rintro p ⟨hp,miss⟩
  let x := extendVec (algebraMap K (Alg K)) p.rep
  by_cases inO : x ∈ O
  case neg => exact Or.inl (Or.inr ⟨hp,inO⟩)
  obtain ⟨z,ind,sp,_,widths,_⟩ := frame p
  let U (i : ℕ) := coordinateAnnihilator (normalPrefix z i)
  have box (i) := (widths i).2
  have ranks (i) (hi : i ≤ 8) : finrank K (U i) = 9-i := by
    have s := coordinateAnnihilator_rank (normalPrefix z i)
    rw [normalPrefix_rank z ind hi] at s
    change i + finrank K (U i) = 9 at s
    omega
  have through (i) (hi : i ≤ 8) : x ∈ baseSpace (U i) := by
    apply Submodule.subset_span
    refine ⟨p.rep,(mem_coordinateAnnihilator _ _).mpr (fun v hv ↦ (dotProduct_comm ..).trans ?_),rfl⟩
    apply (mem_coordinateAnnihilator _ _).mp _ _ (Submodule.mem_span_singleton_self _)
    exact ((normalPrefix_mono z hi).trans_eq ((normalPrefix_full z).trans sp)) hv
  have onF : eval x (geometric F) = 0 := (MvPolynomial.map_eval _ p.rep F).symm.trans
    ((congrArg (algebraMap K (Alg K)) (show eval p.rep F = 0 from hp.1)).trans (map_zero _))
  have proper (i) (hi : i ≤ 3) : ∃ y ∈ baseSpace (U i), eval y (geometric F) ≠ 0 := by
    by_contra! all
    exact avoid _ (by rw [baseSpace_finrank,ranks i (by omega)]; omega) all x inO (through i (by omega))
  by_cases good : normalInitialSection F (U 3) 6
  · have bad := fun second ↦ miss ⟨z,ind,sp,box,good,second⟩
    refine Or.inl (Or.inl (Or.inr ⟨U 2,⟨ranks 2 (by decide),cap₂ p z ind box B unit hp.2,bad,proper 2 (by decide)⟩,
      ⟨through 2 (by decide),onF,?_⟩,hp.2⟩))
    intro W hW member
    exact avoid W hW.1.ge hW.2.2 x inO member
  · by_cases fourSpace : ∃ W ∈ sectionLinearComponents (geometric F) (baseSpace (U 3)) 4, x ∈ W
    · obtain ⟨W,hW,member⟩ := fourSpace
      exact Or.inr ⟨hp,z,ind,sp,box,proper 3 le_rfl,W,hW,member⟩
    · exact Or.inl (Or.inl (Or.inl ⟨U 3,⟨ranks 3 (by decide),cap₃ p z ind box B unit hp.2,good,proper 3 le_rfl⟩,
        ⟨through 3 (by decide),onF,fun W hw hx ↦ fourSpace ⟨W,hw,hx⟩⟩,hp.2⟩))

theorem singularCount (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K]  :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ), 1 ≤ B →
      CardBound {p ∈ atHeight (hypersurface F) B | sevenfoldNormalMinimumSections F p ∧
        ¬hasRegularMinimumSections (s := 2) F p} (C*B^(7+(0:ℝ))) := by
  obtain ⟨A,hA,cap₃⟩ := minimumPrefix_height lattice K 8 3 (by decide) (by decide)
  obtain ⟨D,hD,cap₂⟩ := minimumPrefix_height lattice K 8 2 (by decide) (by decide)
  obtain ⟨c,hc,first⟩ := SharpSections.initialSingular K 8 3 6 (by decide) (by decide) (by decide) rfl hA
  obtain ⟨d,hd,second⟩ := SharpSections.initialSingular K 8 2 7 (by decide) (by decide) (by decide) rfl hD
  refine ⟨c+d,add_pos hc hd,?_⟩
  intro F B hB
  have exponent : (8:ℝ)-1+(0:ℝ) = 7+(0:ℝ) := by ring
  rw [add_mul,← exponent]
  apply ((first F B hB).union (second F B hB)).subset
  rintro p ⟨hp,⟨z,ind,span,box,n₃,n₂⟩,miss⟩
  let V (j) := coordinateAnnihilator (normalPrefix z j)
  have rank {j} (hj : j ≤ 8) : finrank K (V j) = 9-j := by
    have h := coordinateAnnihilator_rank (normalPrefix z j)
    rw [normalPrefix_rank z ind hj] at h
    change j + finrank K (V j) = 9 at h
    omega
  have through {j} (hj : j ≤ 8) : p.rep ∈ V j := by
    have le := (normalPrefix_mono z hj).trans_eq ((normalPrefix_full z).trans span)
    exact (mem_coordinateAnnihilator _ _).mpr fun y hy ↦ (dotProduct_comm ..).trans
      ((mem_coordinateAnnihilator _ _).mp (le hy) p.rep (Submodule.mem_span_singleton_self _))
  by_cases mark : markedIntegralSection F (V 3) p.rep 6
  · exact Or.inr ⟨hp,V 2,rank (by decide),cap₂ p z ind box B hB hp.2,n₂,through (by decide),
      fun other ↦ miss ⟨z,ind,span,box,mark,other⟩⟩
  · exact Or.inl ⟨hp,V 3,rank (by decide),cap₃ p z ind box B hB hp.2,n₃,through (by decide),mark⟩

theorem flags (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] {L : ℝ}
    (smallToLarge : ∀ F : Poly (Alg K) 9, F.IsHomogeneous 3 → Irreducible F → 8 ≤ effective F →
      affineDim (singularCone F) ≤ 4 →
      (∀ p : Vec (Alg K) 9, 2 ≤ (hessian F p).rank →
        dimAtMost {x : Vec (Alg K) 9 | x ∈ LinearMap.ker (hessian F p).mulVecLin ∧ eval x F = 0} 6) →
      6 ≤ affineDim (gaussCone F))
    (abnormal : sevenfoldAbnormalMinimumEstimate K (0:ℝ)) : sevenfoldShortFlagGeometry K (0:ℝ) L := by
  obtain ⟨b,c,hc,cut⟩ := sevenfoldGaussOpen_height K
  obtain ⟨d,hd,singular⟩ := singularCount lattice K
  obtain ⟨A,hA,hit⟩ := regularMinimum_originalCutoff lattice K 2 _ _ sevenfoldFlag_indices.1
    sevenfoldFlag_indices.2 (by norm_num) sevenfoldFlag_widths
  obtain ⟨M,g,hM,hg,bad⟩ := abnormal
  refine ⟨b,M,A,g+d+c,hM,hA,by positivity,?_⟩
  intro F B geo hB normal eff free scope
  have unit : 1 ≤ B := by linarith
  have large : 6 ≤ affineDim (gaussCone (geometric F)) := by
    rcases scope with large | small
    · exact large
    · have rank : 8 ≤ effective (geometric F) := (effective_baseChange (E := Alg K) F).symm ▸ eff
      exact smallToLarge (geometric F) (geo.1.map _) geo.2 rank small
        (sevenfoldSmallSingular_hessianFibre (geo.1.map _) small)
  obtain ⟨O,comp,avoid,cost⟩ := cut F geo large
  refine ⟨O,comp,avoid,?_⟩
  have outside := (cost B unit).weaken (show c*B^7 ≤ c*B^(7+(0:ℝ)) by
    rw [← Real.rpow_ofNat B 7]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) hc.le)
  rw [add_mul,add_mul]
  apply (((bad F B geo hB normal eff free large).union (singular F B unit)).union outside).subset
  rintro p ⟨res,missing⟩
  by_cases inO : extendVec (algebraMap K (Alg K)) p.rep ∈ O
  · by_cases both : sevenfoldNormalMinimumSections F p
    · refine Or.inl (Or.inr ⟨res.1,both,fun regular ↦ ?_⟩)
      obtain ⟨W,through,short,rank,van⟩ | proper := hit F p B geo.1 unit res.1.2 regular
      · exact missing ⟨inO,W,rank,van,through,short⟩
      · exact res.2.1 proper
    · exact Or.inl (Or.inl ⟨res.1,both⟩)
  · exact Or.inr ⟨res.1,inO⟩

theorem tangents (K : Type) [Field K] [NumberField K] {ε L : ℝ}
    (hε : 0 ≤ ε) (flags : sevenfoldShortFlagGeometry K ε L) : sevenfoldOpenTangentGeometry K ε L := by
  obtain ⟨b,M,A,c,hM,hA,hc,choose⟩ := flags
  obtain ⟨D,allCuts⟩ := sevenfoldSmooth_tangentCuts
  obtain ⟨a,ha,cost⟩ := sevenfoldHyperplaneSections_height K D
  refine ⟨b+(D+1),M,A,c+a,hM,hA,add_pos hc ha,?_⟩
  intro F B geo hB normal rank free scope
  obtain ⟨O,comp,avoid,uncovered⟩ := choose F B geo hB normal rank free scope
  obtain ⟨s,hs,sc⟩ := cubic_singularCodim_exists geo
  have ne : s ≠ 1 := fun eq ↦ normal (eq ▸ sc)
  obtain ⟨e,de,rel⟩ := sc
  have dim : dimAtMost (singularCone (geometric F)) 6 := Or.inr ⟨e,de,by omega⟩
  have eff : 4 ≤ effective (geometric F) := by rw [geometric,effective_baseChange]; omega
  obtain ⟨cuts,size,nz,cases⟩ := allCuts (Alg K) _ (geo.1.map _) geo.2 eff dim
  let O' := {x ∈ O | ∀ l ∈ cuts, l x ≠ 0}
  let ι := algebraMap K (Alg K)
  refine ⟨O',complexity_offHyperplanes comp cuts size,⟨fun U rk van x hx ↦ avoid U rk van x hx.1,?_⟩,?_⟩
  · intro p onF smooth
    obtain ⟨np,van,regular⟩ := geometric_smoothRepresentative onF smooth
    exact cases _ O' np van regular fun l hl x hx ↦ hx.2 l hl
  have unit : 1 ≤ B := by linarith
  have paid := (cost F cuts geo size nz B unit).weaken (show a*B^7 ≤ a*B^(7+ε) by
    apply mul_le_mul_of_nonneg_left _ ha.le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le unit (by norm_num; linarith))
  rw [add_mul]
  apply (uncovered.union paid).subset
  rintro q ⟨res,missing⟩
  by_cases hit : ∃ l ∈ cuts, l (extendVec ι q.rep) = 0
  · exact Or.inr ⟨res.1,hit⟩
  apply Or.inl
  refine ⟨res,?_⟩
  rintro ⟨inO,W,rk,van,onW,short⟩
  exact missing ⟨W,⟨rk,van,extendVec ι q.rep,⟨inO,fun l hl eq ↦ hit ⟨l,hl,eq⟩⟩,
    Submodule.subset_span ⟨_,onW,rfl⟩⟩,onW,short⟩

theorem space
    (K : Type) [Field K] [NumberField K] {ε L : ℝ} (hε : 0 ≤ ε) (hL : 1 ≤ L)
    (geometry : sevenfoldSpaceGeometry K ε L) :
    ∃ M A C : ℝ, 0 < M ∧ 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F →
      2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
      (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
      CardBound (sevenfoldSmoothResidual F B (A*B^(5/8:ℝ)) L) (C*B^(7+ε)) := by
  obtain ⟨M,A,g,c,hM,hA,hg,hc,get⟩ := geometry
  obtain ⟨v,hv,points⟩ := sevenfoldSmoothSpacePoints_proved K hA hL
  refine ⟨M,A,c+v*g,hM,hA,by positivity,?_⟩
  intro F B geo hB normal rank free scope
  obtain ⟨S,spaces,fibres,bad⟩ := get F B geo hB normal rank free scope
  have good := (points F S B g geo hB hg (fun W h ↦ (spaces W h).1) fibres).weaken
    (show v*g*B^7 ≤ v*g*B^(7+ε) by
      rw [← Real.rpow_ofNat B 7]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_add_of_nonneg_right hε)) (by positivity))
  rw [add_mul]
  apply (bad.union good).subset
  intro q hq
  by_cases hit : ∃ W ∈ S, q.rep ∈ W ∧ planeHeight W ≤ A*B^(5/8:ℝ)
  · obtain ⟨W,mem,inside,cap⟩ := hit
    obtain ⟨rk,van⟩ := spaces W mem
    obtain ⟨p,through,smooth,ht⟩ := hq.2.2.2 W inside cap rk van
    exact Or.inr ⟨⟨W,⟨mem,cap,p,van _ through,through,smooth,ht⟩,inside⟩,hq.1.2⟩
  · exact Or.inl ⟨hq,hit⟩

end DimensionGrowth.SharpSeven
