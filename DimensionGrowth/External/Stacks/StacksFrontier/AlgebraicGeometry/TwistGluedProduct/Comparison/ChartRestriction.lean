/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.TwistGluedProduct.Comparison.Sections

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

/-- Evaluate a restricted section through an independently computed transpose.
All changes of section are checked before specializing the schemes and modules. -/
private theorem restrict_apply_of_transpose {X Y : Scheme.{u}} (p : Y ⟶ X)
    [IsOpenImmersion p] {M : X.Modules} {N : Y.Modules}
    (φ : (Scheme.Modules.pullback p).obj M ⟶ N) (e : (Scheme.Modules.restrictFunctor p).obj M ⟶ N)
    (he : e = ((Scheme.Modules.restrictFunctorIsoPullback p).app M).hom ≫ φ)
    {ψ : M ⟶ (Scheme.Modules.pushforward p).obj N} (hψ : transpose p M φ = ψ)
    (T : X.Opens) (i : p ''ᵁ (p ⁻¹ᵁ T) ⟶ T) (s : M.val.obj (op T))
    {D : Type*} (ev : N.val.obj (op (p ⁻¹ᵁ T)) → D)
    {z : D} (hz : ev (ψ.val.app (op T) s) = z) :
    ev (e.val.app (op (p ⁻¹ᵁ T)) (M.val.map i.op s)) = z := by
  rw [restrict_val_app_eq_transpose p φ e he T i s, hψ]
  exact hz

/- Work with independent graded rings before specializing to two affine opens. -/
section Graded

universe w'
variable {R₁ R₂ : Type u} {σ : Type w} {τ : Type w'}
  [CommRing R₁] [CommRing R₂] [SetLike σ R₁] [AddSubgroupClass σ R₁]
  [SetLike τ R₂] [AddSubgroupClass τ R₂]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
  (ψ : 𝒜 →+*ᵍ ℬ)
  (p : AlgebraicGeometry.Proj ℬ ⟶ (mapDomain 𝒜 ℬ ψ).toScheme)
  (g : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜)
  (hg : p ≫ (projMapData 𝒜 ℬ ψ).hom = g)
  (hpi : p ≫ (mapDomain 𝒜 ℬ ψ).ι = 𝟙 (AlgebraicGeometry.Proj ℬ))
variable [IsOpenImmersion g]

private theorem graded_restrict_val (n : ℤ)
    (φ : (Scheme.Modules.pullback g).obj (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n)
    (e : (Scheme.Modules.restrictFunctor g).obj (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n)
    (he : e = ((Scheme.Modules.restrictFunctorIsoPullback g).app (twistingSheaf 𝒜 n)).hom ≫ φ)
    (hψ : transpose g (twistingSheaf 𝒜 n) φ =
      twistTranspose p (projMapData 𝒜 ℬ ψ).hom (mapDomain 𝒜 ℬ ψ).ι g hg hpi
        (twistingSheaf 𝒜 n) (twistingSheaf ℬ n) ((projMapData 𝒜 ℬ ψ).twistMap n))
    (T : (AlgebraicGeometry.Proj 𝒜).Opens) (i : g ''ᵁ (g ⁻¹ᵁ T) ⟶ T)
    (s : (twistingSheaf 𝒜 n).val.obj (op T)) (y : ↥(g ⁻¹ᵁ T))
    (hm : (y.val : AlgebraicGeometry.Proj ℬ) ∈ mapDomain 𝒜 ℬ ψ)
    (hbp : basePoint 𝒜 ℬ ψ ⟨y.val, hm⟩ ∈ T) :
    (e.val.app (op (g ⁻¹ᵁ T)) ((twistingSheaf 𝒜 n).val.map i.op s)).val y =
      twistFibreMap 𝒜 ℬ ψ ⟨y.val, hm⟩ (s.val ⟨basePoint 𝒜 ℬ ψ ⟨y.val, hm⟩, hbp⟩) := by
  exact restrict_apply_of_transpose g φ e he hψ T i s (fun z ↦ z.val y)
    (twistTranspose_app_val 𝒜 ℬ ψ p g hg hpi n T s y hm hbp)

end Graded

/-! ### Tag 01NO's chart-level comparison, at a point -/

section Chart

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (h : W ≤ U)
  (hW : IsAffineOpen W) (hU : IsAffineOpen U)

/-- Tag 01NO's chart comparison is the restriction-to-pullback comparison followed by Tag 01NO's
isomorphism on the pullback: one delta step, taken at the level of morphisms. -/
public theorem restrictTwistIso_hom_eq (n : ℤ) :
    (restrictTwistIso A W U h hW hU n).hom =
      ((Scheme.Modules.restrictFunctorIsoPullback
            (projInclusionMap A W U h hW hU)).app (twistingSheaf (A.grading U) n)).hom ≫
        (projInclusionTwistIso A W U h hW hU n).hom := rfl

set_option maxHeartbeats 800000 in
-- unifying the two readings of the restricted twisting-sheaf sections in `exact` is slow
/-- **The pointwise value of Tag 01NO's chart comparison, over the preimage of an open of the
larger chart.** -/
public theorem restrictTwistIso_val_app_preimage (n : ℤ)
    (T₀ : (AlgebraicGeometry.Proj (A.grading U)).Opens)
    (i : projInclusionMap A W U h hW hU ''ᵁ
      (projInclusionMap A W U h hW hU ⁻¹ᵁ T₀) ⟶ T₀)
    (s : (twistingSheaf (A.grading U) n).val.obj (op T₀))
    (y : ↥(projInclusionMap A W U h hW hU ⁻¹ᵁ T₀))
    (hm : (y.val : AlgebraicGeometry.Proj (A.grading W)) ∈
      mapDomain (A.grading U) (A.grading W) (A.res h))
    (hbp : basePoint (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩ ∈ T₀) :
    ((restrictTwistIso A W U h hW hU n).hom.val.app
          (op (projInclusionMap A W U h hW hU ⁻¹ᵁ T₀))
          ((twistingSheaf (A.grading U) n).val.map i.op s)).val y
      = twistFibreMap (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩
          (s.val ⟨basePoint (A.grading U) (A.grading W) (A.res h) ⟨y.val, hm⟩, hbp⟩) := by
  exact graded_restrict_val (A.grading U) (A.grading W) (A.res h)
    (projInclusionTopSection A W U h hW hU) (projInclusionMap A W U h hW hU)
    (projInclusionMap_eq_comp A W U h hW hU) (projInclusionTopSection_ι A W U h hW hU)
    n (projInclusionTwistIso A W U h hW hU n).hom (restrictTwistIso A W U h hW hU n).hom
    (restrictTwistIso_hom_eq A W U h hW hU n) (transpose_projInclusionTwistIso A W U h hW hU n)
    T₀ i s y hm hbp

end Chart

end Stacks.AlgebraicGeometry.TwistGluedProduct

end
