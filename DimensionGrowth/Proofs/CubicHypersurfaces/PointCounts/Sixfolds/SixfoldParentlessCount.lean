/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldParentlessFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldParentlessCharts
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannChartHeights

/-! The point-fibre proof of the sixfold count in the short-section counts for cubic fivefolds and
sixfolds. Both geometric conditions on the point come from the same principal open, and the
arithmetic counts use pivot charts in the original eight coordinates. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem sixfold_parentless_pointCount (K : Type) [Field K] [NumberField K] :
    ∃ a > (0:ℝ), ∀ (F : Poly K 8) (x : Vec K 8), F.IsHomogeneous 3 →
      let y := extendVec (algebraMap K (Alg K)) x
      (cubicCodimThreeThrough (geometric F) y).Finite → (cubicCodimThreeThrough (geometric F) y).ncard ≤ 6 →
      dimAtMost (cubicDirectionCone (geometric F) y) 5 → ∀ H ≥ (1:ℝ),
      CardBound {W : Submodule K (Vec K 8) | finrank K W = 4 ∧ planeHeight W ≤ 2*H ∧
        (∀ z ∈ W, eval z F = 0) ∧ x ∈ W ∧ ¬∃ P : Submodule (Alg K) (Vec (Alg K) 8),
          finrank (Alg K) P = 5 ∧ (∀ z ∈ P, eval z (geometric F) = 0) ∧ baseSpace W ≤ P} (a*H^2) := by
  classical
  obtain ⟨b,family⟩ := sixfold_parentless_chartCover
  obtain ⟨C,hC,count⟩ := grassmannChart_heightCount K 4 4 8 b 1
  let E := Fin 4 ⊕ Fin 4 ≃ Fin 8
  refine ⟨(Fintype.card E+1)*C*4,by positivity,?_⟩
  intro F x hom y finite cap dim H hH
  let ι := algebraMap K (Alg K)
  choose Z comp dimension cover using family (Alg K) (geometric F) y (hom.map _) finite cap dim
  let M (e : E) := {v : Vec K 16 | extendVec ι v ∈ Z e ∧ planeHeight (LinearMap.range (chartSectionMap e v)) ≤ 2*H}
  let part (e : E) := (fun v ↦ LinearMap.range (chartSectionMap e v)) '' M e
  have each (e : E) : CardBound (part e) (C*(2*H)^2) := by
    have size := count e (Z e) (comp e) (dimension e) (2*H) (by linarith)
    exact ⟨size.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le size.1)).trans size.2⟩
  apply (cardBound_of_finite_cover _ part ?_ each).weaken
  · calc
      _ ≤ (Fintype.card E+1)*(C*(2*H)^2) := by gcongr; linarith
      _ = _ := by ring
  rintro W ⟨rk,short,van,through,noParent⟩
  obtain ⟨e,v,eq,base⟩ := subspace_frameChart (r := 4) (s := 4) rfl W rk
  have extEq : LinearMap.range (chartSectionMap e (extendVec ι v)) = baseSpace W :=
    SetLike.coe_injective ((chartSectionMap_range e _).trans base.symm)
  apply Exists.intro e
  refine ⟨v,⟨cover e _ (base.le (Submodule.subset_span ⟨_,through,rfl⟩))
    (fun z hz ↦ baseSpace_vanishesOn W F van z (base.ge hz)) (extEq ▸ noParent),eq ▸ short⟩,eq.symm⟩

/-- The bounded open, its geometric parents, and the uniform K-point
fibre estimate for use in the shell double count. -/
theorem sixfoldParentlessFibres : sixfoldParentlessFibreCount := by
  intro K _ _
  obtain ⟨a,ha,count⟩ := sixfold_parentless_pointCount K
  obtain ⟨C,_,maximal⟩ := normalCubic_codimTwoSpaces
  refine ⟨5+⌈C⌉₊*2,a,ha,?_⟩
  intro F geo normal rank
  obtain ⟨s,_,cod⟩ := cubic_singularCodim_exists geo
  have ne : s ≠ 1 := fun eq ↦ normal (eq ▸ cod)
  obtain ⟨v,dim,rel⟩ := cod
  have sing : dimAtMost (singularCone (geometric F)) 5 := Or.inr ⟨v,dim,by omega⟩
  have rk : 4 ≤ effective (geometric F) := (effective_baseChange (E := Alg K) F).symm ▸ (by omega : 4 ≤ effective F)
  obtain ⟨finite,cap⟩ := maximal (Alg K) 5 (geometric F) (geo.1.map _) geo.2 rk sing
  obtain ⟨r,G,pos,deg,hom,proper,fibres⟩ := cubic_genericDirections_of_boundedMaximalSpaces
    (d := 4) (geo.1.map _) geo.2 rk finite (Nat.cast_le.mp (cap.trans (Nat.le_ceil C)))
  refine ⟨r,G,pos,deg,hom,proper,fun x onF good ↦ (fibres x onF good).1,?_⟩
  intro x onF good
  let ι := algebraMap K (Alg K)
  have lift : eval (extendVec ι x) (geometric F) = 0 := (MvPolynomial.map_eval ι x F).symm.trans
    ((congrArg ι onF).trans (map_zero ι))
  obtain ⟨⟨fin,num⟩,directionDim⟩ := fibres _ lift good
  exact count F x geo.1 fin num directionDim

end DimensionGrowth
