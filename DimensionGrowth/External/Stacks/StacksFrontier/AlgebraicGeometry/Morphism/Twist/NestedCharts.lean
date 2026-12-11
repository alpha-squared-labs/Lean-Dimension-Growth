/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.Charts

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjShared
open Stacks.AlgebraicGeometry.ProjTwistChain
open Stacks.AlgebraicGeometry.ProjTwistCompare
open Stacks.AlgebraicGeometry.RelativeProj
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProjTwists
open Stacks.AlgebraicGeometry.RelativeProjMapDomain
open Stacks.AlgebraicGeometry.Tag07ZGMorphism

namespace Stacks.AlgebraicGeometry.Tag07ZGTwist


universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

variable (ψ : SheafGradedAlgebraHom A B)

/-! ### The two chart identifications of Tag 01NR over a nested pair -/

section TwoCharts

open Stacks.AlgebraicGeometry.ChartTransRelativeProj

variable (A)

/-- **For a nested pair of affine opens of the base, the glued comparison of Tag 01NO is the
nested one.** `cmpGen` is glued from the comparisons through the charts of the affine opens below
both; over the inverse image of such an affine open `r` the nested cocycle identifies the
comparison through `r` with the nested comparison, and the affine opens below the smaller member
cover its inverse image. -/
public theorem cmpGen_agreeOn_cmpNested (n : ℤ) (hcoc : IsNestedCocycle A n)
    (T U : S.Opens) (h : T ≤ U) (hT : IsAffineOpen T) (hU : IsAffineOpen U)
    (hpre : (relativeProj A).toBase ⁻¹ᵁ T ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ T) :
    AgreeOn (cmpGen A T U hT hU n hpre hcoc) (cmpNested A T U h hT hU n) V hV hV := by
  refine agreeOn_of_cover (isSheaf_pushChart A T hT n) (cmpGen A T U hT hU n hpre hcoc)
    (cmpNested A T U h hT hU n)
    (fun r : {r : S.affineOpens // (r.val : S.Opens) ≤ T} =>
      (relativeProj A).toBase ⁻¹ᵁ (r.val.val : S.Opens))
    (fun r V₀ hV₀ hV₁ hV₀r s => ?_) V hV hV (hV.trans (le_iSup_preimage_affine_le A T))
  have hrT : (r.val.val : S.Opens) ≤ T := r.property
  have hrU : (r.val.val : S.Opens) ≤ U := r.property.trans h
  refine (cmpGen_agreeOn_meetLoc A T U hT hU n hpre hcoc r.val hrT hrU V₀ hV₀ hV₀r s).trans ?_
  exact agreeOn_of_isComposite (meetLoc A T U hT hU n ⟨r.val, le_inf hrT hrU⟩)
    (cmpNested A T U h hT hU n) (cmpNested A (r.val.val : S.Opens) T hrT r.val.property hT n)
    (cmpNested A (r.val.val : S.Opens) U hrU r.val.property hU n) V₀ hV₀r hV₀r hV₁
    (isComposite_meetLoc A T U hT hU n ⟨r.val, le_inf hrT hrU⟩ hrT hrU V₀ hV₀r)
    (hcoc (r.val.val : S.Opens) T U hrT h hrU r.val.property hT hU V₀ hV₀r hV₁) s

/-- **The nested comparison of Tag 01NO composes with the glued comparison through a smaller
chart.** This is `Stacks.AlgebraicGeometry.ChartTransRelativeProj.cmpGen_comp` with its first
factor traded for the nested comparison by
`Stacks.AlgebraicGeometry.Tag07ZGTwist.cmpGen_agreeOn_cmpNested`. -/
public theorem isComposite_cmpNested_cmpGen (n : ℤ) (hc : IsNestedCocycle A n)
    (T U R : S.Opens) (h : T ≤ U) (hT : IsAffineOpen T) (hU : IsAffineOpen U)
    (hR : IsAffineOpen R)
    (hpre : (relativeProj A).toBase ⁻¹ᵁ T ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (hRT : (relativeProj A).toBase ⁻¹ᵁ R ≤ (relativeProj A).toBase ⁻¹ᵁ T)
    (hRU : (relativeProj A).toBase ⁻¹ᵁ R ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (V : (relativeProj A).scheme.Opens) (hVR : V ≤ (relativeProj A).toBase ⁻¹ᵁ R)
    (hVT : V ≤ (relativeProj A).toBase ⁻¹ᵁ T) :
    IsComposite (cmpNested A T U h hT hU n) (cmpGen A R T hR hT n hRT hc)
      (cmpGen A R U hR hU n hRU hc) V hVR hVT :=
  isComposite_of_agreeOn (cmpNested A T U h hT hU n) (cmpGen A T U hT hU n hpre hc)
    (cmpGen A R T hR hT n hRT hc) (cmpGen A R U hR hU n hRU hc) V hVR hVT hVT
    (fun s => (cmpGen_agreeOn_cmpNested A n hc T U h hT hU hpre V hVT s).symm)
    (cmpGen_comp A n hc R T U hR hT hU hRT hpre hRU V hVR hVT)

/-- Cancelling a local isomorphism against its own inverse, at the level of variables. -/
public theorem symm_app_apply_of_isComposite {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N P : PresheafOfModules.{u} 𝒪} {W₀ W₁ : Opens X}
    (e₀ : TopCat.Sheaf.LocalModuleEquiv M N W₁) (e₁ : TopCat.Sheaf.LocalModuleEquiv N P W₀)
    (e₂ : TopCat.Sheaf.LocalModuleEquiv M P W₀) {V : Opens X} (hV₀ : V ≤ W₀) (hV₁ : V ≤ W₁)
    (hc : ChartTransRelativeProj.IsComposite e₀ e₁ e₂ V hV₀ hV₁) (s : M.obj (op V)) :
    ((e₁.app V hV₀).symm) (e₂.app V hV₀ s) = e₀.app V hV₁ s :=
  (congrArg (fun z => ((e₁.app V hV₀).symm) z) (hc s).symm).trans
    (LinearEquiv.symm_apply_apply (e₁.app V hV₀) (e₀.app V hV₁ s))

/-- **Over an open inside the inverse image of an affine open of the base below the smaller
member, the non-nested chart transition of the glued twists is Tag 01NO's nested comparison.**
The transition cancels the smaller affine open's two glued comparisons
(`Stacks.AlgebraicGeometry.GluedTwistAlgebra.trans_app_cmpGen`), and the nested comparison
composes with them in the same way. -/
public theorem trans_eq_cmpNested_of_le (n : ℤ) (hc : IsNestedCocycle A n)
    (m l r : S.affineOpens) (h : (l.val : S.Opens) ≤ (m.val : S.Opens))
    (hrl : (r.val : S.Opens) ≤ (l.val : S.Opens))
    {V : (relativeProj A).scheme.Opens} (hVr : V ≤ GluedTwistAlgebra.cover A r)
    (hVm : V ≤ GluedTwistAlgebra.cover A m) (hVl : V ≤ GluedTwistAlgebra.cover A l)
    (s : (GluedTwistAlgebra.chartModule A n m).obj (op V)) :
    (modelData A n hc).trans m l hVm hVl s
      = (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property m.property
          n).app V hVl s := by
  have hpre : GluedTwistAlgebra.cover A l ≤ GluedTwistAlgebra.cover A m :=
    GluedTwistAlgebra.cover_mono A h
  have hRT : GluedTwistAlgebra.cover A r ≤ GluedTwistAlgebra.cover A l :=
    GluedTwistAlgebra.cover_mono A hrl
  have hRU : GluedTwistAlgebra.cover A r ≤ GluedTwistAlgebra.cover A m := hRT.trans hpre
  refine Eq.trans (GluedTwistAlgebra.trans_app_cmpGen A n hc m l r
    (le_inf hRU hRT) hVr hVm hVl s) ?_
  exact symm_app_apply_of_isComposite
    (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property m.property n)
    (cmpGen A (r.val : S.Opens) (l.val : S.Opens) r.property l.property n hRT hc)
    (cmpGen A (r.val : S.Opens) (m.val : S.Opens) r.property m.property n hRU hc) hVr hVl
    (isComposite_cmpNested_cmpGen A n hc (l.val : S.Opens) (m.val : S.Opens) (r.val : S.Opens)
      h l.property m.property r.property hpre hRT hRU V hVr hVl) s

/-- **The chart comparison of the glued twists, as a local isomorphism** over the inverse image of
an affine open of the base: over an open inside that inverse image the sections of the glued twist
are the sections of that chart's own absolute twist, compatibly with the restriction maps. -/
public def chartSectionsLoc (n : ℤ) (hc : IsNestedCocycle A n) (m : S.affineOpens) :
    TopCat.Sheaf.LocalModuleEquiv (gluedTwist A n hc).val
      (GluedTwistAlgebra.chartModule A n m) (GluedTwistAlgebra.cover A m) where
  app _V hV := GluedTwistAlgebra.chartSections A n hc m hV
  naturality hV hWV s := GluedTwistAlgebra.chartSections_resLE A n hc m hV hWV s

/-- The local isomorphism acts by the chart comparison, by definition. -/
public theorem chartSectionsLoc_app (n : ℤ) (hc : IsNestedCocycle A n) (m : S.affineOpens)
    (V : (relativeProj A).scheme.Opens) (hV : V ≤ GluedTwistAlgebra.cover A m)
    (x : (gluedTwist A n hc).val.obj (op V)) :
    (chartSectionsLoc A n hc m).app V hV x = GluedTwistAlgebra.chartSections A n hc m hV x :=
  rfl

/-- **Over an open inside the inverse image of an affine open of the base below the smaller
member, Tag 01NO's nested comparison carries the chart comparison of the larger member to that of
the smaller one.** There the non-nested chart transition of the glued twists is the nested
comparison (`trans_eq_cmpNested_of_le`), and the transition carries one chart comparison to the
other by Stacks 00AL
(`Stacks.AlgebraicGeometry.GluedTwistAlgebra.trans_chartSections`). -/
public theorem cmpNested_chartSections_of_le (n : ℤ) (hc : IsNestedCocycle A n)
    (m l r : S.affineOpens) (h : (l.val : S.Opens) ≤ (m.val : S.Opens))
    (hrl : (r.val : S.Opens) ≤ (l.val : S.Opens)) (V : (relativeProj A).scheme.Opens)
    (hVl : V ≤ GluedTwistAlgebra.cover A l) (hVm : V ≤ GluedTwistAlgebra.cover A m)
    (hVr : V ≤ GluedTwistAlgebra.cover A r) (x : (gluedTwist A n hc).val.obj (op V)) :
    (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property m.property n).app V hVl
        (GluedTwistAlgebra.chartSections A n hc m hVm x)
      = GluedTwistAlgebra.chartSections A n hc l hVl x :=
  (trans_eq_cmpNested_of_le A n hc m l r h hrl hVr hVm hVl
      (GluedTwistAlgebra.chartSections A n hc m hVm x)).symm.trans
    (GluedTwistAlgebra.trans_chartSections A n hc m l hVm hVl x)

/-- The same statement read as a composition law for the local isomorphisms. -/
public theorem isComposite_chartSections_of_le (n : ℤ) (hc : IsNestedCocycle A n)
    (m l r : S.affineOpens) (h : (l.val : S.Opens) ≤ (m.val : S.Opens))
    (hrl : (r.val : S.Opens) ≤ (l.val : S.Opens)) (V : (relativeProj A).scheme.Opens)
    (hVl : V ≤ GluedTwistAlgebra.cover A l) (hVm : V ≤ GluedTwistAlgebra.cover A m)
    (hVr : V ≤ GluedTwistAlgebra.cover A r) :
    IsComposite (chartSectionsLoc A n hc m)
      (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property m.property n)
      (chartSectionsLoc A n hc l) V hVl hVm := by
  intro x
  refine Eq.trans (congrArg (fun z =>
    (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property m.property n).app V hVl z)
    (chartSectionsLoc_app A n hc m V hVm x)) ?_
  refine Eq.trans (cmpNested_chartSections_of_le A n hc m l r h hrl V hVl hVm hVr x) ?_
  exact (chartSectionsLoc_app A n hc l V hVl x).symm

/-- **Tag 01NO's nested comparison carries the chart comparison of the glued twists over the
larger affine open of the base to the one over the smaller**, over every open inside the inverse
image of the smaller one. The affine opens of the base below the smaller member cover that
inverse image, and a composition law for local isomorphisms is local. -/
public theorem isComposite_chartSections (n : ℤ) (hc : IsNestedCocycle A n)
    (m l : S.affineOpens) (h : (l.val : S.Opens) ≤ (m.val : S.Opens))
    (V : (relativeProj A).scheme.Opens) (hVl : V ≤ GluedTwistAlgebra.cover A l)
    (hVm : V ≤ GluedTwistAlgebra.cover A m) :
    IsComposite (chartSectionsLoc A n hc m)
      (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property m.property n)
      (chartSectionsLoc A n hc l) V hVl hVm :=
  isComposite_of_cover (isSheaf_pushChart A (l.val : S.Opens) l.property n)
    (chartSectionsLoc A n hc m) (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property
        m.property n)
    (chartSectionsLoc A n hc l)
    (fun r : {r : S.affineOpens // (r.val : S.Opens) ≤ (l.val : S.Opens)} =>
      GluedTwistAlgebra.cover A r.val)
    (fun r V₀ hV₀ hV₁ hV₀r =>
      isComposite_chartSections_of_le A n hc m l r.val h r.property V₀ hV₀ hV₁ hV₀r)
    V hVl hVm (hVl.trans (le_iSup_preimage_affine_le A (l.val : S.Opens)))

/-- The raw form of `isComposite_chartSections`: over an open inside the inverse image of the
smaller affine open of the base, Tag 01NO's nested comparison carries the chart comparison of the
larger affine open to that of the smaller. -/
public theorem cmpNested_chartSections (n : ℤ) (hc : IsNestedCocycle A n) (m l : S.affineOpens)
    (h : (l.val : S.Opens) ≤ (m.val : S.Opens)) (V : (relativeProj A).scheme.Opens)
    (hVl : V ≤ GluedTwistAlgebra.cover A l) (hVm : V ≤ GluedTwistAlgebra.cover A m)
    (x : (gluedTwist A n hc).val.obj (op V)) :
    (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property m.property n).app V hVl
        (GluedTwistAlgebra.chartSections A n hc m hVm x)
      = GluedTwistAlgebra.chartSections A n hc l hVl x := by
  refine Eq.trans (congrArg (fun z =>
    (cmpNested A (l.val : S.Opens) (m.val : S.Opens) h l.property m.property n).app V hVl z)
    (chartSectionsLoc_app A n hc m V hVm x).symm) ?_
  refine Eq.trans (isComposite_apply (isComposite_chartSections A n hc m l h V hVl hVm) x) ?_
  exact chartSectionsLoc_app A n hc l V hVl x

end TwoCharts

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
