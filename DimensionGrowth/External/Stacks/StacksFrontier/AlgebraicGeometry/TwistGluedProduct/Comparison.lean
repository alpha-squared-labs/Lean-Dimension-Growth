/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.TwistGluedProduct.Comparison.Overlap

/-!
# Tag 01NR's glued twist comparison is multiplicative

`StacksFrontier/AlgebraicGeometry/TwistDataConstruction/Absolute.lean` records two obstructions to a
product on the glued twists of a relative projective spectrum: the nested cocycle
`Stacks.AlgebraicGeometry.ChartTransRelativeProj.IsNestedCocycle`, and the multiplicativity of
the glued comparison `Stacks.AlgebraicGeometry.ChartTransRelativeProj.cmpGen` between two charts.
The first is now discharged by `Stacks.AlgebraicGeometry.ProjTwistCocycle.isNestedCocycle`. **This
file discharges the second**, together with the corresponding statement for the unit section.

## Main results

The chain runs from Tag 01NO's chart-level comparison to the glued one.

* `Stacks.AlgebraicGeometry.TwistGluedProduct.restrictTwistIso_val_app_preimage`: **the pointwise
  value of Tag 01NO's chart-level comparison `…ChartTransRelativeProj.restrictTwistIso` on a
  section.** It is Tag 01MY's fibre comparison `…ProjTwistCompare.twistFibreMap` applied to the
  value of the section at the image point, and nothing else. This is the statement the whole file
  turns on, and nothing in either tree had it:
  `StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/Basic.lean` records that the only
  declarations whose statements mention `restrictTwistIso` are its definition, the `pushNested`
  and `cmpNested` computations, and two unproved predicates.
* `Stacks.AlgebraicGeometry.TwistGluedProduct.chartLeg_val_preimage` and `chartLeg_val`: the same
  read through `…NestedCocycleTail.chartLeg`, which is the form `cmpNested` is computed in. Every
  statement below is in that spelling, for the reason recorded in the implementation notes.
* `Stacks.AlgebraicGeometry.TwistGluedProduct.chartLeg_mul` and `chartLeg_one`: the chart-level
  comparison carries the canonical product of two absolute twist sections to the product of their
  images, and the unit section to the unit section.
* `Stacks.AlgebraicGeometry.TwistGluedProduct.cmpNested_mul` and `cmpNested_one`: the same for the
  pushed-forward comparison `…ChartTransRelativeProj.cmpNested` of a **base-nested** pair of affine
  opens, read on sections over an open of the relative projective spectrum.
* `Stacks.AlgebraicGeometry.TwistGluedProduct.meetLoc_mul` and `meetLoc_one`: the same for
  `…ChartTransRelativeProj.meetLoc`, the comparison through a third chart which the glued one is
  glued from. Both are
  instances of the generic cancellation lemmas `isMul_of_model` and `isOne_of_model`.
* `Stacks.AlgebraicGeometry.TwistGluedProduct.cmpGen_mul` and `cmpGen_one`: **the deliverable.**
  The glued comparison `…ChartTransRelativeProj.cmpGen`, for a pair of affine opens of the base
  whose inverse images are nested, respects the canonical product in all integer degrees and the
  unit section in degree zero.

Auxiliary statements: the generic ones, with every ingredient a variable, are
`restrictIso_val_app_map`, `transpose_val_app`, `restrict_val_app_eq_transpose`, `chartLeg_apply`,
`isMul_of_model`, `isOne_of_model`, `push_resLE_val`, `push_resLE_product` and
`push_resLE_unit`; at the instance, `restrictTwistIso_hom_eq`, `image_mem_of_image_le`,
`resLE_cmpGen_eq_meetLoc`, `resLE_cmpGen_mul` and `resLE_cmpGen_one`.

## Implementation notes: the route, and why this one

**Everything is pointwise.** A section of `twistingSheaf 𝒜 n` over an open is a dependent family
of homogeneous fractions, so two sections are equal as soon as their values agree at every point;
and `…TwistRigidity.absoluteTwistProduct_apply` says the canonical product has, at each point, the
product of the two values. Since Tag 01MY's fibre comparison is a **ring homomorphism**,
multiplicativity and unitality of anything computed pointwise by it are `map_mul` and `map_one`.

The one thing missing was that pointwise computation for `restrictTwistIso`. It is obtained here by
crossing to the adjoint transpose, where the computation already existed:

* `restrictTwistIso` is `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback` followed by
  Tag 01NO's isomorphism on the pullback. The unit of the pullback--pushforward adjunction factors
  through the unit of the restriction adjunction across that first factor
  (`…ProjTwistTheta.restrictUnit_comp_map_restrictFunctorIsoPullback`, read on sections as
  `…ProjTwistCompTwistMap.pullbackSectionOn_eq_restrictIso`), so the chart comparison on a
  restricted section **is** the adjoint transpose of Tag 01NO's isomorphism on the section
  upstairs: that is `restrict_val_app_eq_transpose`.
* `…ProjTwistCocycle.transpose_projInclusionTwistIso` identifies that transpose with
  `…ProjTwistCocycle.twistTranspose` at Tag 01MY's twist map, and
  `…ProjTwistCocycle.twistTranspose_app_val` computes *that* at a point as the fibre comparison.

Composing the two gives the value over the preimage `p ⁻¹ᵁ T₀` of an open of the larger chart
(`restrictTwistIso_val_app_preimage`). Every consumer below meets it there: the open of the
smaller chart is `chart W hW ⁻¹ᵁ V`, which `…NestedCocycleReduction.chart_preimage_eq` identifies
with `p ⁻¹ᵁ (chart U hU ⁻¹ᵁ V)`. So `chartLeg_val` takes that identification of opens as a free
hypothesis and substitutes it away, and no transport of opens is ever performed underneath a
`val.app`.

The alternative route, transporting
`…TwistMultCompat.projInclusionTwistIso_preserves_products` — Tag 01NO's own
multiplication-compatibility assertion, which is an equation of morphisms on the **tensor sheaf**
of the pullbacks — across the `restrictFunctorIsoPullback` factor and onto sections, is not
used: it requires reading a `tensorSheafMap` on sections through a sheafification, and the
pointwise route above needs no tensor sheaf at all.

**Elaboration costs.**

* Supplying the factorisation of `restrictTwistIso` as an *implicit* argument determined by `rfl`
  is a `whnf` timeout: the comparison is then spelled as the composite in the conclusion and has to
  be matched against `restrictTwistIso` underneath a `val.app`. The delta step is therefore taken
  once, at the level of morphisms, by `restrictTwistIso_hom_eq`, and the subject of
  `restrict_val_app_eq_transpose` is an explicit argument.
* Extending the value from `p ⁻¹ᵁ T₀` to an arbitrary open `T` with a free inclusion
  `p ''ᵁ T ⟶ T₀` by one naturality step along `T ≤ p ⁻¹ᵁ T₀` does not work.
  Assembled at the instance from `PresheafOfModules.naturality_apply` and
  `…NestedCocycleReduction.restrict_val_map` it is `maximum recursion depth`; packaged as a
  generic lemma with every ingredient a variable it elaborates and is then a **kernel**
  deterministic timeout. Taking the identification of opens as a hypothesis and substituting it
  away costs nothing and loses no generality: see the paragraph above.
* **The decisive cost is the statement shape, not the proof.** A declaration whose *statement*
  applies `(restrictTwistIso …).hom.val.app (op T)` to a section of the twist over `p ''ᵁ T`
  obliges the kernel to identify the two readings of the restricted sections, which
  `StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/DegreeSection.lean` puts at about two
  minutes apiece; one occurrence per declaration is affordable and three are a kernel timeout.
  Every statement below is therefore spelled with `…NestedCocycleTail.chartLeg`, whose *declared*
  domain is the restricted sections, so the identification is paid once inside `chartLeg`'s own
  definition and the kernel only ever substitutes into it. That is exactly the remedy that file's
  "what does help" paragraph prescribes.
* For the same reason `…ChartCocycleRigidity.IsLegMultiplicative` is **not** discharged here even
  though `chartLeg_mul` is its content: that predicate is stated with three occurrences of the
  costly shape, so a declaration proving it cannot be checked at the stock kernel budget. Closing
  it needs the predicate itself restated through `chartLeg`, in the file that defines it.
* **The cancellation step must take the local isomorphisms, not functions coerced from them.**
  `meetLoc` is a comparison through a third chart cancelled against another, so its
  multiplicativity is a statement about nine comparisons and three products. Stated over plain
  functions — the nine comparisons passed as `fun x => e.app V hV x` — it exceeds the
  elaborator's recursion depth, because the nine carrier types then have to be inferred from the
  lambdas and each is a `↥` of a pushed-forward twist at a concrete chart. Stated over
  `TopCat.Sheaf.LocalModuleEquiv`, as `isMul_of_model` and `isOne_of_model` are, the types are
  read off the comparisons' own types and nothing is inferred. Two intermediate
  spellings fail: the chain written with `Eq.trans` on
  `…ChartTransRelativeProj.IsComposite` and `cmpNested_mul` (`maximum recursion depth` at the
  first `Eq.trans`), and the same with the products wrapped in a `def` declared at the
  pushed-forward spelling (`maximum recursion depth` again, now in the wrapper's own transport).
* One limit is raised: since the Lean v4.35.0 bump the kernel check of
  `restrictTwistIso_val_app_preimage`'s proof exceeds the stock budget (its statement alone
  checks), so that declaration carries `set_option maxHeartbeats 800000`. Nothing else is raised.

**What is not done.** `Stacks.AlgebraicGeometry.RelativeProjTwists.ChartData` and `TwistData` are
still absent, and nothing here supplies them: the glued pieces are one sheaf of modules per integer
degree, their quasi-coherence is not proved, the homogeneous-section map `ψ` of a `TwistData` and
its three compatibilities are not constructed, and the associativity, commutativity and unit laws
of the glued product -- which are statements about the glued sheaves, not about the comparison --
are not proved here either. What this file closes is exactly the named blocker: the comparison
between two charts is multiplicative, so a product defined chart by chart is well defined.

No `stacks` attribute is attached to any declaration below. Tag 01NO's
multiplication-compatibility assertion is already carried by
`…TwistMultCompat.projInclusionTwistIso_preserves_products`, and Tag 01NR asks for a complete
twist datum, which this is not.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
-/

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

/-! ### The glued comparison -/

section Glue

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W U : S.Opens) (hW : IsAffineOpen W)
  (hU : IsAffineOpen U)
  (hpre : (relativeProj A).toBase ⁻¹ᵁ W ≤ (relativeProj A).toBase ⁻¹ᵁ U)

/-- **Over an open inside the inverse image of an affine open of the base below both, the glued
comparison restricted from a larger open is the member's own comparison through its own chart.**
This is the naturality of the glued comparison followed by
`Stacks.AlgebraicGeometry.ChartTransRelativeProj.cmpGen_agreeOn_meetLoc`, and it is the only
handle the glueing step uses. -/
public theorem resLE_cmpGen_eq_meetLoc (n : ℤ) (hcoc : IsNestedCocycle A n)
    (p : S.affineOpens) (hpW : (p.val : S.Opens) ≤ W) (hpU : (p.val : S.Opens) ≤ U)
    (V V₀ : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (hV₀ : V₀ ≤ V) (hV₀p : V₀ ≤ (relativeProj A).toBase ⁻¹ᵁ (p.val : S.Opens))
    (t : (twistingSheaf (A.grading U) n).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n)).resLE hV₀
        ((cmpGen A W U hW hU n hpre hcoc).app V hV t)
      = (meetLoc A W U hW hU n ⟨p, le_inf hpW hpU⟩).app V₀ hV₀p
          ((pushforwardVal ((relativeProj A).chart U hU)
            (twistingSheaf (A.grading U) n)).resLE hV₀ t) := by
  refine Eq.trans ((cmpGen A W U hW hU n hpre hcoc).naturality hV hV₀ t).symm ?_
  exact cmpGen_agreeOn_meetLoc A W U hW hU n hpre hcoc p hpW hpU V₀ (hV₀.trans hV) hV₀p _

/-- **The glued comparison respects the canonical product over one member of the cover.** Both
sides are restricted to the inverse image of an affine open of the base below both, where the
glued comparison is that member's own comparison through its own chart.

Split off from `cmpGen_mul` so that no declaration carries both the covering argument and this
chain: assembled into one declaration the pair is a `whnf` timeout. -/
public theorem resLE_cmpGen_mul (i j : ℤ) (hci : IsNestedCocycle A i) (hcj : IsNestedCocycle A j)
    (hcij : IsNestedCocycle A (i + j)) (p : S.affineOpens) (hpW : (p.val : S.Opens) ≤ W)
    (hpU : (p.val : S.Opens) ≤ U) (V V₀ : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) (hV₀ : V₀ ≤ V)
    (hV₀p : V₀ ≤ (relativeProj A).toBase ⁻¹ᵁ (p.val : S.Opens))
    (a : (twistingSheaf (A.grading U) i).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V)))
    (b : (twistingSheaf (A.grading U) j).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (pushforwardVal ((relativeProj A).chart W hW)
          (twistingSheaf (A.grading W) (i + j))).resLE hV₀
        ((cmpGen A W U hW hU (i + j) hpre hcij).app V hV
          (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V) a b))
      = (pushforwardVal ((relativeProj A).chart W hW)
          (twistingSheaf (A.grading W) (i + j))).resLE hV₀
          (absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V)
            ((cmpGen A W U hW hU i hpre hci).app V hV a)
            ((cmpGen A W U hW hU j hpre hcj).app V hV b)) := by
  have h₀ := resLE_cmpGen_eq_meetLoc A W U hW hU hpre (i + j) hcij p hpW hpU V V₀ hV hV₀ hV₀p
    (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V) a b)
  have hₐ := resLE_cmpGen_eq_meetLoc A W U hW hU hpre i hci p hpW hpU V V₀ hV hV₀ hV₀p a
  have h_b := resLE_cmpGen_eq_meetLoc A W U hW hU hpre j hcj p hpW hpU V V₀ hV hV₀ hV₀p b
  have hprodU := push_resLE_product (A.grading U) ((relativeProj A).chart U hU) i j hV₀ a b
  have hprodW := push_resLE_product (A.grading W) ((relativeProj A).chart W hW) i j hV₀
    ((cmpGen A W U hW hU i hpre hci).app V hV a)
    ((cmpGen A W U hW hU j hpre hcj).app V hV b)
  have hmeet := meetLoc_mul A W U hW hU i j ⟨p, le_inf hpW hpU⟩ V₀ hV₀p
    ((pushforwardVal ((relativeProj A).chart U hU) (twistingSheaf (A.grading U) i)).resLE hV₀ a)
    ((pushforwardVal ((relativeProj A).chart U hU) (twistingSheaf (A.grading U) j)).resLE hV₀ b)
  refine h₀.trans ?_
  refine Eq.trans (congrArg
    (fun z => (meetLoc A W U hW hU (i + j) ⟨p, le_inf hpW hpU⟩).app V₀ hV₀p z) hprodU) ?_
  refine hmeet.trans ?_
  refine Eq.trans ?_ hprodW.symm
  exact congrArg₂ (absoluteTwistProduct (A.grading W) i j
      ((relativeProj A).chart W hW ⁻¹ᵁ V₀)) hₐ.symm h_b.symm

/-- Two sections of the pushed-forward twist over `V` are equal when their restrictions to the
inverse images of the affine opens of the base below both `W` and `U` are. -/
private theorem eq_of_resLE_eq (n : ℤ) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) (hVU : V ≤ (relativeProj A).toBase ⁻¹ᵁ U)
    (x y : (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n)).obj
      (op V))
    (h : ∀ r : {r : S.affineOpens // (r.val : S.Opens) ≤ W ⊓ U},
      (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n)).resLE
          (inf_le_left : V ⊓ (relativeProj A).toBase ⁻¹ᵁ (r.val.val : S.Opens) ≤ V) x
        = (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) n)).resLE
          (inf_le_left : V ⊓ (relativeProj A).toBase ⁻¹ᵁ (r.val.val : S.Opens) ≤ V) y) :
    x = y :=
  TopCat.Sheaf.eq_of_locally_eq_of_isSheafPresheaf (isSheaf_pushChart A W hW n)
    (fun r : {r : S.affineOpens // (r.val : S.Opens) ≤ W ⊓ U} =>
      V ⊓ (relativeProj A).toBase ⁻¹ᵁ (r.val.val : S.Opens)) (fun _ => inf_le_left)
    (TopCat.Sheaf.le_iSup_inf_of_le (le_iSup_preimage_inf A W U V hV hVU)) h

/-- **The glued comparison respects the canonical product**, in all integer degrees, on the
sections over every open of the relative projective spectrum inside the inverse image of the
smaller affine open.

Checked on the cover of the open by the inverse images of the affine opens of the base below both,
with `resLE_cmpGen_mul` supplying the equation over each member. -/
public theorem cmpGen_mul (i j : ℤ) (hci : IsNestedCocycle A i) (hcj : IsNestedCocycle A j)
    (hcij : IsNestedCocycle A (i + j)) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (a : (twistingSheaf (A.grading U) i).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V)))
    (b : (twistingSheaf (A.grading U) j).val.obj
      (op ((relativeProj A).chart U hU ⁻¹ᵁ V))) :
    (cmpGen A W U hW hU (i + j) hpre hcij).app V hV
        (absoluteTwistProduct (A.grading U) i j ((relativeProj A).chart U hU ⁻¹ᵁ V) a b)
      = absoluteTwistProduct (A.grading W) i j ((relativeProj A).chart W hW ⁻¹ᵁ V)
          ((cmpGen A W U hW hU i hpre hci).app V hV a)
          ((cmpGen A W U hW hU j hpre hcj).app V hV b) :=
  eq_of_resLE_eq A W U hW (i + j) V hV (hV.trans hpre) _ _ fun r =>
    resLE_cmpGen_mul A W U hW hU hpre i j hci hcj hcij r.val
      (r.property.trans (inf_le_left : W ⊓ U ≤ W)) (r.property.trans (inf_le_right : W ⊓ U ≤ U)) V
      (V ⊓ (relativeProj A).toBase ⁻¹ᵁ (r.val.val : S.Opens)) hV inf_le_left inf_le_right a b

/-- **The glued comparison carries the unit section of the degree-zero twist to the unit section
over one member of the cover.** -/
public theorem resLE_cmpGen_one (hcoc : IsNestedCocycle A 0) (p : S.affineOpens)
    (hpW : (p.val : S.Opens) ≤ W) (hpU : (p.val : S.Opens) ≤ U)
    (V V₀ : (relativeProj A).scheme.Opens) (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W)
    (hV₀ : V₀ ≤ V) (hV₀p : V₀ ≤ (relativeProj A).toBase ⁻¹ᵁ (p.val : S.Opens)) :
    (pushforwardVal ((relativeProj A).chart W hW) (twistingSheaf (A.grading W) 0)).resLE hV₀
        ((cmpGen A W U hW hU 0 hpre hcoc).app V hV
          (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V)))
      = (pushforwardVal ((relativeProj A).chart W hW)
          (twistingSheaf (A.grading W) 0)).resLE hV₀
          (absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V)) := by
  have h₀ := resLE_cmpGen_eq_meetLoc A W U hW hU hpre 0 hcoc p hpW hpU V V₀ hV hV₀ hV₀p
    (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V))
  have hunitU := push_resLE_unit (A.grading U) ((relativeProj A).chart U hU) hV₀
  have hunitW := push_resLE_unit (A.grading W) ((relativeProj A).chart W hW) hV₀
  have hmeet := meetLoc_one A W U hW hU ⟨p, le_inf hpW hpU⟩ V₀ hV₀p
  refine h₀.trans ?_
  refine Eq.trans (congrArg
    (fun z => (meetLoc A W U hW hU 0 ⟨p, le_inf hpW hpU⟩).app V₀ hV₀p z) hunitU) ?_
  exact hmeet.trans hunitW.symm

/-- **The glued comparison carries the unit section of the degree-zero twist to the unit
section.** Checked on the same cover. -/
public theorem cmpGen_one (hcoc : IsNestedCocycle A 0) (V : (relativeProj A).scheme.Opens)
    (hV : V ≤ (relativeProj A).toBase ⁻¹ᵁ W) :
    (cmpGen A W U hW hU 0 hpre hcoc).app V hV
        (absoluteTwistUnit (A.grading U) ((relativeProj A).chart U hU ⁻¹ᵁ V))
      = absoluteTwistUnit (A.grading W) ((relativeProj A).chart W hW ⁻¹ᵁ V) :=
  eq_of_resLE_eq A W U hW 0 V hV (hV.trans hpre) _ _ fun r =>
    resLE_cmpGen_one A W U hW hU hpre hcoc r.val
      (r.property.trans (inf_le_left : W ⊓ U ≤ W)) (r.property.trans (inf_le_right : W ⊓ U ≤ U)) V
      (V ⊓ (relativeProj A).toBase ⁻¹ᵁ (r.val.val : S.Opens)) hV inf_le_left inf_le_right

end Glue

end Stacks.AlgebraicGeometry.TwistGluedProduct

end
