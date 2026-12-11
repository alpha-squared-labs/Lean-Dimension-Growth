/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldGaussOpen
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSingularSpaces
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.InitialSectionCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! The two initial sections in the sevenfold count with large Gauss image use the same ordered annihilator
frame. Normal sections singular at the marked point have already been
counted in original height. On the other normal sections the two lists
produce either a proper integral section or a contained three-space. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The first three and the first two normal vectors give the two
sections. The frame retains all eight individual width bounds. -/
def sevenfoldNormalMinimumSections {K : Type} [Field K] [NumberField K] (F : Poly K 9)
    (p : Point K 9) : Prop :=
  ∃ z : Fin 8 → Vec K 9, LinearIndependent K z ∧
    Submodule.span K (Set.range z) = coordinateAnnihilator (K ∙ p.rep) ∧
    (∀ i, z i ∈ integralBox K 9 (pointNormalWidth p i)) ∧
    normalInitialSection F (coordinateAnnihilator (normalPrefix z 3)) 6 ∧
    normalInitialSection F (coordinateAnnihilator (normalPrefix z 2)) 7

/-- Simultaneous normality can fail to give two marked sections only
at a singular point of one of the two normal sections in that frame. -/
theorem sevenfoldNormalMinimum_singularCount (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ), 1 ≤ B →
      CardBound {p ∈ atHeight (hypersurface F) B | sevenfoldNormalMinimumSections F p ∧
        ¬hasRegularMinimumSections (s := 2) F p} (C*B^(7+ε)) := by
  obtain ⟨A,hA,cap₃⟩ := minimumPrefix_height lattice K 8 3 (by decide) (by decide)
  obtain ⟨D,hD,cap₂⟩ := minimumPrefix_height lattice K 8 2 (by decide) (by decide)
  obtain ⟨c,hc,first⟩ := initialSingularPoints_at_cutoff K 8 3 6 (by decide) (by decide) (by decide) rfl hA hε
  obtain ⟨d,hd,second⟩ := initialSingularPoints_at_cutoff K 8 2 7 (by decide) (by decide) (by decide) rfl hD hε
  refine ⟨c+d,add_pos hc hd,?_⟩
  intro F B hB
  have exponent : (8:ℝ)-1+ε = 7+ε := by ring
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

/-- The arithmetic obligation counts original points admitting no
common normal frame. It uses the large Gauss image after vertex reduction. -/
def sevenfoldAbnormalMinimumEstimate (K : Type) [Field K] [NumberField K] (ε : ℝ) : Prop :=
  ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → 2 ≤ B →
    ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) → 6 ≤ affineDim (gaussCone (geometric F)) →
    CardBound {p ∈ atHeight (hypersurface F) B | ¬sevenfoldNormalMinimumSections F p} (c*B^(7+ε))

/-- The large Gauss image provides the open set and pays for its
complement. A regular minimum frame covers a residual point by a contained
space at its original Plücker cutoff, since its integral alternative was
removed at the identical cutoff. -/
theorem sevenfoldShortFlagGeometry_of_initialSections (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] {ε L : ℝ} (hε : 0 < ε)
    (smallToLarge : ∀ F : Poly (Alg K) 9, F.IsHomogeneous 3 → Irreducible F → 8 ≤ effective F →
      affineDim (singularCone F) ≤ 4 →
      (∀ p : Vec (Alg K) 9, 2 ≤ (hessian F p).rank →
        dimAtMost {x : Vec (Alg K) 9 | x ∈ LinearMap.ker (hessian F p).mulVecLin ∧ eval x F = 0} 6) →
      6 ≤ affineDim (gaussCone F))
    (abnormal : sevenfoldAbnormalMinimumEstimate K ε) : sevenfoldShortFlagGeometry K ε L := by
  obtain ⟨b,c,hc,cut⟩ := sevenfoldGaussOpen_height K
  obtain ⟨d,hd,singular⟩ := sevenfoldNormalMinimum_singularCount lattice K hε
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
  have outside := (cost B unit).weaken (show c*B^7 ≤ c*B^(7+ε) by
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

end DimensionGrowth
