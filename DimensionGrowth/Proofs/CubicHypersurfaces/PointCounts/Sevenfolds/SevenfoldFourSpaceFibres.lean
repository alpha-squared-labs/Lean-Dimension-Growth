/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourSpaceCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.GenericFourfoldPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMaximalSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension

/-! Four-spaces through a point in the sevenfold count with large Gauss image. The generic direction cone has
affine dimension at most six. At a second marked vector the tangent
constraints put the candidate five-dimensional vector spaces in a space
of rank at most six. A proper cubic there has finitely many hyperplane
components. Marking the vector therefore leaves at most one parameter. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem sevenfold_fourSpaceFibre_dimension {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) (e : FourSpacePivot) (x : Vec k 9)
    (sweep : dimAtMost (cubicDirectionCone F x) 6)
    (noFive : ∀ P : Submodule k (Vec k 9), finrank k P = 6 → (∀ y ∈ P, eval y F = 0) → x ∉ P) :
    dimAtMost (sevenfoldFourSpaceFibre e F x) 1 := by
  obtain ⟨U,hU⟩ := sevenfold_fourSpaceFibre_chart hom e x
  rw [← hU]
  let lift (w : Vec k 20) := LinearMap.range (chartSectionMap e w)
  have inj : Function.Injective lift := fun A B eq ↦ chartSection_injective e (by
    rw [← chartSectionMap_range,← chartSectionMap_range]
    exact congrArg (fun P : Submodule k (Vec k 9) ↦ (P : Set (Vec k 9))) eq)
  have member (w) (hw : w ∈ U.carrier) := (show w ∈ sevenfoldFourSpaceFibre e F x from hU ▸ hw)
  have van (w) (hw : w ∈ U.carrier) (y) (hy : y ∈ lift w) :=
    (member w hw).2 y ((chartSectionMap_range e w).le hy)
  have through (w) (hw : w ∈ U.carrier) : x ∈ lift w := (chartSectionMap_range e w).ge (member w hw).1
  apply markedSubspaceChart_dimension (r := 4) (h := 0) U e _ sweep (fun w hw y hy ↦
    containedSpace_subset_directionCone (van w hw) (through w hw) ((chartSectionMap_range e w).ge hy))
    1 one_ne_zero (by decide)
  intro _ _ L rank V flags
  apply dimAtMost_zero_of_finite
  apply Set.Finite.of_injOn (f := lift) _ inj.injOn (parentlessLinearComponents_finite (t := 4) hom L rank)
  intro w hw
  obtain ⟨inU,_,inside⟩ := flags w hw
  refine ⟨(LinearMap.finrank_range_of_inj (chartSectionMap_injective e w)).trans (finrank_fin_fun k),
    inside,van w inU,?_⟩
  exact fun ⟨P,rk,zero,le⟩ ↦ noFive P rk zero (le (through w inU))

/-- A single principal open works for every geometric witness on the
cubic. The degrees of both factors are bounded before choosing the form. -/
theorem sevenfold_fourSpacePointGeometry (K : Type) [Field K] [NumberField K] :
    sevenfoldFourSpacePointGeometry K := by
  obtain ⟨D,gaussCut⟩ := sevenfoldGauss_fiveSpaceCut
  obtain ⟨a,_,parents⟩ := normalCubic_codimTwoSpaces
  let M := ⌈a⌉₊
  refine ⟨D+(5+M*2),?_⟩
  intro F geo normal eff large
  let G := geometric F
  have hom : G.IsHomogeneous 3 := geo.1.map _
  have rk : 4 ≤ effective G := by change 4 ≤ effective (geometric F); rw [geometric,effective_baseChange]; omega
  obtain ⟨s,hs,sc⟩ := cubic_singularCodim_exists geo
  have ne : s ≠ 1 := fun eq ↦ normal (eq ▸ sc)
  obtain ⟨v,dim,rel⟩ := sc
  have sing : dimAtMost (singularCone G) 6 := Or.inr ⟨v,dim,by omega⟩
  obtain ⟨finite,num⟩ := parents (Alg K) 6 G hom geo.2 rk sing
  have size : (cubicCodimTwoSpaces (d := 6) G).ncard ≤ M := Nat.cast_le.mp (num.trans (Nat.le_ceil a))
  obtain ⟨r,H,hr,deg,hH,proper,avoid⟩ := gaussCut (Alg K) G hom geo.2 large
  obtain ⟨t,J,ht,cap,hJ,properJ,good⟩ :=
    cubic_genericDirections_of_boundedMaximalSpaces (d := 5) hom geo.2 rk finite size
  refine ⟨r+t,H*J,by omega,Nat.add_le_add deg cap,hH.mul hJ,
    fun dv ↦ (geo.2.prime.dvd_or_dvd dv).elim proper properJ,?_⟩
  intro x onF openAt e
  rw [map_mul] at openAt
  apply sevenfold_fourSpaceFibre_dimension hom e x (good x onF (right_ne_zero_of_mul openAt)).2
  exact fun P rank zero ↦ avoid P rank.ge zero x (left_ne_zero_of_mul openAt)

end DimensionGrowth
