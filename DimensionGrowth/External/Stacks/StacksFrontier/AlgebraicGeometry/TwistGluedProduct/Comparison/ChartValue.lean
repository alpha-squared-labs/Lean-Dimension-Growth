/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.TwistGluedProduct.Comparison.ChartRestriction

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ChartTransNonNested
open Stacks.AlgebraicGeometry.ChartTransRelativeProj
open Stacks.AlgebraicGeometry.NestedCocycleReduction
open Stacks.AlgebraicGeometry.NestedCocycleTail
open Stacks.AlgebraicGeometry.ProjInclusionTwist
open Stacks.AlgebraicGeometry.ProjShared
open Stacks.AlgebraicGeometry.ProjTwistCocycle
open Stacks.AlgebraicGeometry.ProjTwistCompare
open Stacks.AlgebraicGeometry.ProjTwistCompTwistMap
open Stacks.AlgebraicGeometry.PullbackUnit
open Stacks.AlgebraicGeometry.PushforwardCocycle
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProjTwists

namespace Stacks.AlgebraicGeometry.TwistGluedProduct

attribute [local implicit_reducible] AlgebraicGeometry.Proj

universe u w

/-! ### Tag 01NO's chart-level comparison, at a point -/

section Chart

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (h : W ≤ U)
  (hW : IsAffineOpen W) (hU : IsAffineOpen U)

/-- **The pointwise value of one leg of Tag 01NO's chart comparison, over the preimage of an open
of the larger chart.** Read through `Stacks.AlgebraicGeometry.NestedCocycleTail.chartLeg`, which
is the form `…ChartTransRelativeProj.cmpNested` is computed in and the form every statement below
uses: `chartLeg` has the restricted sections as its *declared* domain, so no statement below asks
the kernel to identify the two readings of them. -/
public theorem chartLeg_val_preimage (n : ℤ)
    (T₀ : (AlgebraicGeometry.Proj (A.grading U)).Opens)
    (i : projInclusionMap A W U h hW hU ''ᵁ
      (projInclusionMap A W U h hW hU ⁻¹ᵁ T₀) ⟶ T₀)
    (s : (twistingSheaf (A.grading U) n).val.obj (op T₀))
    (y : ↥(projInclusionMap A W U h hW hU ⁻¹ᵁ T₀))
    (hm : (y.val : AlgebraicGeometry.Proj (A.grading W)) ∈
      mapDomain (A.grading U) (A.grading W) (A.res h))
    (hbp : basePoint (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩ ∈ T₀) :
    (chartLeg (projInclusionMap A W U h hW hU)
          (restrictTwistIso A W U h hW hU n) i s).val y
      = twistFibreMap (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩
          (s.val ⟨basePoint (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩, hbp⟩) := by
  -- the two readings of the restricted section, met before the comparison is applied to it
  have hs : (twistingSheaf (A.grading U) n :
        (AlgebraicGeometry.Proj (A.grading U)).Modules).val.map i.op s =
      (twistingSheaf (A.grading U) n).val.map i.op s := rfl
  exact (TwistRigidity.twist_val_congr (A.grading W)
      ((chartLeg_apply (projInclusionMap A W U h hW hU)
        (restrictTwistIso A W U h hW hU n) i s).trans
        (congrArg (fun x => (restrictTwistIso A W U h hW hU n).hom.val.app
          (op (projInclusionMap A W U h hW hU ⁻¹ᵁ T₀)) x) hs)) y).trans
    (restrictTwistIso_val_app_preimage A W U h hW hU n T₀ i s y hm hbp)

/-- **The pointwise value of one leg of Tag 01NO's chart comparison over an open of the smaller
chart which is the preimage of an open of the larger one**, with that identification of opens
supplied as a free hypothesis rather than by its canonical proof.

The identification is substituted away, which costs nothing. Deducing the statement for an
unrelated open instead, by one naturality step along `T ≤ p ⁻¹ᵁ T₀`, elaborates and is then a
**kernel** deterministic timeout; see the implementation notes. No generality is lost: every
consumer below meets the hypothesis. -/
public theorem chartLeg_val (n : ℤ)
    {T : (AlgebraicGeometry.Proj (A.grading W)).Opens}
    {T₀ : (AlgebraicGeometry.Proj (A.grading U)).Opens}
    (hq : T = projInclusionMap A W U h hW hU ⁻¹ᵁ T₀)
    (j : projInclusionMap A W U h hW hU ''ᵁ T ⟶ T₀)
    (s : (twistingSheaf (A.grading U) n).val.obj (op T₀)) (y : ↥T)
    (hm : (y.val : AlgebraicGeometry.Proj (A.grading W)) ∈
      mapDomain (A.grading U) (A.grading W) (A.res h))
    (hbp : basePoint (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩ ∈ T₀) :
    (chartLeg (projInclusionMap A W U h hW hU)
          (restrictTwistIso A W U h hW hU n) j s).val y
      = twistFibreMap (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩
          (s.val ⟨basePoint (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩, hbp⟩) := by
  subst hq
  exact chartLeg_val_preimage A W U h hW hU n T₀ j s y hm hbp

/-- The image, under the transition morphism, of a point of an open of the smaller chart lies in
any open containing the image of that open. -/
public theorem image_mem_of_image_le
    (T : (AlgebraicGeometry.Proj (A.grading W)).Opens)
    (T₀ : (AlgebraicGeometry.Proj (A.grading U)).Opens)
    (j : projInclusionMap A W U h hW hU ''ᵁ T ⟶ T₀) (y : ↥T)
    (hm : (y.val : AlgebraicGeometry.Proj (A.grading W)) ∈
      mapDomain (A.grading U) (A.grading W) (A.res h)) :
    basePoint (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩ ∈ T₀ := by
  have hb := basePoint_of_section (A.grading U) (A.grading W) (A.res h)
    (projInclusionTopSection A W U h hW hU) (projInclusionMap A W U h hW hU)
    (projInclusionMap_eq_comp A W U h hW hU) (projInclusionTopSection_ι A W U h hW hU) y.val hm
  have himg : (projInclusionMap A W U h hW hU).base y.val ∈ T₀ := j.le ⟨y.val, y.property, rfl⟩
  rw [hb]
  exact himg

end Chart

end Stacks.AlgebraicGeometry.TwistGluedProduct

end
