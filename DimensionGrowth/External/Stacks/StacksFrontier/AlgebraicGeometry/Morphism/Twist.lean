/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.Refinement

/-!
# Tag 07ZG, assertion (3): the maps on twists

Let `ψ : A ⟶ B` be a homomorphism of quasi-coherent graded `𝒪_S`-algebras, let `U(ψ)` be the open
of `Proj_S(B)` on which it induces a morphism and let `r_ψ : U(ψ) ⟶ Proj_S(A)` be that morphism.
Tag 07ZG's third assertion attaches to `ψ` a map

`θ_n : r_ψ^* 𝒪_{Proj_S(A)}(n) ⟶ 𝒪_{Proj_S(B)}(n)|_{U(ψ)}`

for every `n : ℤ`, described on the piece of `U(ψ)` over an affine open `U` of the base by the
absolute comparison map of Tag 01MY for `ψ_U`.

This file writes the affine-local description down and proves that it determines `θ_n`.

## Main definitions

* `Stacks.AlgebraicGeometry.Tag07ZGTwist.relativeTwist`: the `n`-th twist of a relative projective
  spectrum, the `n`-th homogeneous piece of the glued graded algebra of Tag 01NR.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.chartTwistIso`: the inverse image of the `n`-th relative
  twist along the chart over an affine open `U` of the base is the absolute `n`-th twist on
  `Proj Γ(U, A)`. This is the chart identification of Tag 01NR read on the inverse image.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.chartSourceIso` and `chartTargetIso`: the resulting
  identifications of the inverse images along the inclusion of a piece of `U(ψ)` of the source and
  target of `θ_n` with the source and target of the absolute comparison map of Tag 01MY for `ψ_U`.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.relativeTwistChart`: **the affine-local comparison map.**
  Tag 01MY's `θ` for `ψ_U`, conjugated by those two identifications, as a morphism between the
  inverse images along the inclusion of the piece over `U` of the source and target of `θ_n`.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.chartTheta`: **the adjoint transpose of Tag 01NR's chart
  identification**, a morphism from the `n`-th relative twist to the direct image along the chart
  of the absolute `n`-th twist. This is the form of the chart identification whose sections are
  computable, and the two-chart compatibility is proved there and transposed back.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.relativeChartSections`: Stacks 00AL's comparison map for
  the glued twists, read at the `n`-th relative twist.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.twistMapAt`: **Tag 01MY's comparison map read at given
  legs.** A morphism from a scheme to the domain of definition presents the comparison map between
  the inverse images along the two composites, which are named by two equations, so that neither
  the homomorphism nor its domain of definition occurs in the type. This is the form in which the
  comparison maps of a composite compose and in which they can be transported along an equality of
  homomorphisms.

## Main results

* `Stacks.AlgebraicGeometry.Tag07ZGTwist.relativeTwistMap_unique`: **the affine-local description
  determines the maps on twists.** Two candidates for `θ_n` whose inverse image along the
  inclusion of every piece of `U(ψ)` is the affine-local comparison map are equal.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.chartTwistIso_hom_eq`: **the chart identifications of Tag
  01NR at two nested affine opens of the base agree.** For affine opens `T ⊆ U` of the base, the
  identification over `T` is the identification over `U` pulled back along the chart transition,
  followed by Tag 01NO's comparison
  `Stacks.AlgebraicGeometry.ProjInclusionTwist.projInclusionTwistIso`. This is the compatibility
  the previous round recorded as the one thing missing for the existence of `θ_n`, and it is the
  main content of this file.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.cmpGen_agreeOn_cmpNested`: for a nested pair of affine
  opens of the base, the *glued* comparison of Tag 01NO is the *nested* one. `ChartData`'s
  identifications are glued from the former and Tag 01NO's isomorphism is the latter, so this is
  what connects the two.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.chartTheta_comp_pushNested`: the same compatibility on
  the direct-image side of the adjunction, where the sections are computable.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.twistMapAt_comp`: **Tag 01MZ's third assertion in
  composable form.** Tag 01MY's comparison maps read at legs out of one scheme compose, so the
  assertion can be chained; this is what a glueing argument over a cover of the base needs, and
  the congruence isomorphisms that the assertion carries are absorbed into the legs.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.twistMapAt_nested`: **the comparison maps of Tag 01MY
  over a nested pair of affine opens of the base are compatible with the comparison maps of the
  restrictions.** This is the agreement of the affine-local data of `θ_n` on a nested overlap,
  read at the absolute level, and it is the mathematical content of the existence of `θ_n`.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.twistMapAt_congr`: Tag 01MY's comparison map transported
  along an **equality of graded ring homomorphisms**, which is what the two factorizations of a
  single homomorphism `Γ(U, A) ⟶ Γ(T, B)` need.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.localApp_eq_of_refine`: **local data on a cover whose
  overlaps are covered by members below both, compatible for nested pairs, satisfy the
  compatibility hypothesis of
  `Stacks.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover` for every pair.**
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.twistMapAt_comp_leg`: **Tag 01MY's comparison map read at
  legs is pseudo-natural in the leg.** Precomposing the presenting morphism with a further
  morphism of schemes gives the inverse image of the comparison map at the original legs,
  conjugated by the pseudofunctoriality identifications of the inverse image.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.pullback_five_comp_leg` and `pullback_three_comp_leg`: the
  same pseudo-naturality for an arbitrary morphism between two inverse images, and for an
  arbitrary morphism out of one inverse image — the shapes of Tag 01MY's comparison map and of a
  chart identification.
* `Stacks.AlgebraicGeometry.Tag07ZGTwist.three_comp_leg_nested` and
  `three_comp_leg_nested_proj`: **a nested compatibility of a morphism out of an inverse image,
  read at one canonical pair of legs, holds at every pair of legs.** This is the whole transport
  the affine-local comparison map of `θ_n` needs, at the level of variables; the second form has
  the two projective spectra and the two absolute twists substituted, which is what makes its
  concrete instances affordable.

## The route

The source of `θ_n` is an inverse image along `r_ψ` and the target an inverse image along the
inclusion of `U(ψ)`, so over the piece of `U(ψ)` over an affine open `U` of the base both become
inverse images along the two legs of Tag 07ZG's defining square for `r_ψ`:
`Stacks.AlgebraicGeometry.Tag07ZGMorphism.homOfLE_comp_relativeMapHom` factors the inclusion of the
piece followed by `r_ψ` through the absolute morphism of Tag 01MY and the chart of `Proj_S(A)`, and
`AlgebraicGeometry.Scheme.Hom.isoImage_inv_ι` factors the inclusion of the piece followed by the
inclusion of `U(ψ)` through the inclusion of the absolute domain of definition and the chart of
`Proj_S(B)`. Pseudofunctoriality of the inverse image turns each factorization into an
identification, and the chart identifications of Tag 01NR replace the inverse image of a relative
twist along a chart by the absolute twist on that chart. What is left between the two is exactly
the source and target of Tag 01MY's comparison map for `ψ_U`.

Uniqueness is then the separation half
`Stacks.AlgebraicGeometry.Tag07ZGTwistLocality.twistMap_ext`: the pieces cover `U(ψ)`, so a
morphism of sheaves of modules on `U(ψ)` is determined by its restrictions to them, and the
restriction along an open immersion is the inverse image by
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`.

## Implementation notes

The inclusion of the piece over `U` into `U(ψ)` is composed with `r_ψ` and with the inclusion of
`U(ψ)` into factorizations that both begin with the *inverse* of
`AlgebraicGeometry.Scheme.Hom.isoImage`, rather than with the identification of the piece with the
absolute domain of definition in the other direction. That keeps `chartSourceIso` and
`chartTargetIso` composites of components of the pseudofunctoriality isomorphisms and of the chart
identification, with no inverse of a functor image to cancel; the price is that the affine-local
comparison map is the inverse image of Tag 01MY's `θ` along an isomorphism of schemes rather than
`θ` itself.

## How the two chart identifications are compared

`ChartData` carries one identification per chart and no relation between two of them. The relation
is recovered from the glueing datum the identifications come from, and the passage between the
inverse-image side — where the identifications live and where the sections carry no description —
and the direct-image side — where a section over an open of the relative Proj *is* a section over
its inverse image — is the adjunction.

* `Stacks.AlgebraicGeometry.PushforwardCocycle.transpose_cocycle` turns the composition law on the
  inverse-image side into one on the direct-image side, and the transpose is a bijection, so the
  implication can be run backwards: the identity of the two transposes *is* the identity of the
  two morphisms out of the inverse image.
* The transpose of a chart identification is `chartTheta`, the restriction unit followed by the
  direct image of Tag 01NR's identification; over an open inside the inverse image of the affine
  open it acts by Stacks 00AL's comparison map `relativeChartSections`.
* The transpose of Tag 01NO's twist isomorphism, pushed forward, is
  `Stacks.AlgebraicGeometry.ChartTransRelativeProj.pushNested`, whose action on sections is
  `cmpNested`.
* Stacks 00AL's comparison maps at two charts differ by the glueing datum's transition, which for
  the glued twists is `Stacks.AlgebraicGeometry.ChartTransRelativeProj.cmpGen`. Over a *nested*
  pair of affine opens of the base that glued comparison is the *nested* one, by the nested
  cocycle of Tag 01MZ: `cmpGen_agreeOn_cmpNested`.

## Where the existence of `θ_n` is

**The existence of `θ_n` is not proved in this file.** The pieces of `U(ψ)` cover it and the
affine-local comparison maps above are the local data, so what is owed is their agreement on
overlaps, which `Stacks.AlgebraicGeometry.Tag07ZGMorphism.chartImage_inf_eq_iSup` reduces to the
case of a nested pair `T ⊆ U` of affine opens of the base, and that nested agreement at the
absolute level is `twistMapAt_nested`. The glueing machinery is here too:
`localApp_eq_of_refine` turns the nested compatibility into the compatibility hypothesis of
`Stacks.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover` for an arbitrary pair,
for exactly the refinement `chartImage_inf_eq_iSup` supplies.

The nested agreement of the affine-local comparison maps themselves is
`Stacks.AlgebraicGeometry.Tag07ZGTwist.relativeTwistChart_nested` in
`StacksFrontier/AlgebraicGeometry/Morphism/TwistGlue.lean`, and `θ_n` is
`Stacks.AlgebraicGeometry.Tag07ZGTwist.relativeTwistMap` in
`StacksFrontier/AlgebraicGeometry/Morphism/TwistExists.lean`, where it is glued from the local data.

**The two halves of that agreement must name the comparison map of the restriction
`Γ(U, A) ⟶ Γ(T, A)` the same way, because identifying the two available spellings exceeds the
kernel's budget.**
`chartTwistIso_hom_eq` names it
`Stacks.AlgebraicGeometry.ProjInclusionTwist.projInclusionTwistIso`, whose six factors are written
with the bundle spellings `(projMapData …).hom` and `(projMapData …).twistMap n`, while
`twistMapAt_nested` names it `twistMapAt` of `Stacks.AlgebraicGeometry.ProjTwistCompare.twistMap`,
written with `mapHom` and `twistMap`. The two spellings are equal by
`Stacks.AlgebraicGeometry.ProjTwistCompare.projMapData_hom` and `projMapData_twistMap`, both
`rfl`, and converting the two *composites* into one another is not available: asked for by `rfl`
after `Stacks.AlgebraicGeometry.ProjInclusionTwist.projInclusionTwistMap_eq`, and asked for
through `simp only` with those two equations, the kernel exceeds its deterministic budget both
ways. `StacksFrontier/AlgebraicGeometry/ProjInclusionTwist/Legs.lean` builds the comparison in the
`mapHom`/`twistMap` spelling instead of converting into it, by taking the translation at the level
of variables; `Stacks.AlgebraicGeometry.Tag07ZGTwist.chartTwistIso_hom_eq_twistMapAt` is the
two-chart compatibility with Tag 01NO's comparison map replaced by `twistMapAt` at the legs
`Stacks.AlgebraicGeometry.RelativeProj.projInclusionMap` and the identity, so both halves name
it the same way.

**The pseudo-naturality of the comparison maps in their leg is proved here.** The comparison map
of the restriction appears in `twistMapAt_nested` at a leg out of `U(ψ_T)` and in
`chartTwistIso_hom_eq_twistMapAt` at a leg out of `Proj Γ(T, A)`, and the first leg is the second
precomposed with `mapHom (A.grading T) (B.grading T) (ψ.sectionHom T)`, since the inclusion of a
domain of definition is a monomorphism. Conjugating the two-chart compatibility into the piece
over `T` therefore asks for the inverse image along a morphism of a comparison map at a leg, which
is the comparison map at the composed leg conjugated by the pseudofunctoriality isomorphisms. That
is `twistMapAt_comp_leg`, whose content is
`AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity` read at a module together with the
naturality of the pseudofunctoriality identification; `pullback_three_comp_leg` is the companion
for a morphism out of an inverse image whose target is not itself an inverse image, which is the
shape of a chart identification, and `three_comp_leg_nested` assembles the two into the whole
nested compatibility — all at the level of variables.

**The transport of the two-chart compatibility to the legs out of a piece of `U(ψ)` is
`Stacks.AlgebraicGeometry.Tag07ZGTwist.chartTwistIso_hom_nested`.** The general transport,
abstracting over the two projective spectra as *schemes*, cannot be instantiated at a concrete
pair of affine opens of the base: each instance asks the kernel to check
`Stacks.AlgebraicGeometry.ProjTwistCompare.twistingSheaf (A.grading T) n` at the type
`(AlgebraicGeometry.Proj (A.grading T)).Modules` once for every sheaf of modules it abstracts
over, the kernel carries no reducibility attributes, and unfolding `AlgebraicGeometry.Proj` that
often exceeds its deterministic budget although elaboration succeeds. The substitution is
therefore taken **once, at the level of variables**, in `three_comp_leg_nested_proj`, which is
`three_comp_leg_nested` with the two spectra, the domain of definition and the two absolute twists
put in; every concrete instance is then a substitution and demands no conversion.

**The agreement of the affine-local comparison maps themselves is proved in the sibling file.**
`relativeTwistChart` is Tag 01MY's `θ` for `ψ_U` conjugated by `chartSourceIso` and
`chartTargetIso`, and each of those is the three-factor transport of a chart identification
followed by the pseudofunctoriality identifications of the two legs of the defining square;
`chartTwistIso_hom_nested` read for `A` and for `B` through that conjugation, with
`twistMapAt_nested` spliced between them, is the nested agreement, and the glueing from there is
`localApp_eq_of_refine` and
`Stacks.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover`.

**The affine opens of the base are indexed by `AlgebraicGeometry.Scheme.affineOpens` from
`chartTwistIso` onwards**, the same spelling as the glueing layer of the chart identifications,
because converting a statement of the size of the two-chart compatibility between that spelling
and `Stacks.AlgebraicGeometry.RelativeProjMapDomain.AffineOpen` costs the whole deterministic
budget. The declarations above `chartTwistIso` keep the second spelling, where no projection of
the affine open occurs inside a statement and the two are interchangeable for free.

## Implementation notes

The elaboration budget at this instance is the binding constraint, and the following facts shape
the proofs below.

* **A statement about a `TopCat.Sheaf.LocalModuleEquiv`'s `naturality` cannot be reached at these
  comparisons**, neither by projecting it nor by instantiating a generic naturality lemma at the
  concrete comparison: both exhaust the recursion limit, as
  `StacksFrontier/AlgebraicGeometry/ChartTransNonNested/RelativeProj.lean` already records. Every
  cover argument below therefore goes through the generic `agreeOn_of_cover` and
  `isComposite_of_cover`, whose conclusions are applications of `AgreeOn` and `IsComposite` and
  never mention a component.
* **The identification of the pieces of Tag 01NR's twist datum with Tag 01NO's glued twists is a
  chain of delta steps through every structure literal the datum is assembled from.** It is
  survivable in a *statement* and not in a proof term matched against a goal. It is therefore
  taken once, in `toGluedSection`, and every statement downstream is phrased in the vocabulary of
  `relativeChartSections`, which is built from it. `toGluedSection` is the component of the
  identity isomorphism `relativeTwistIso`, so the chain is taken at the level of sheaves, where the
  kernel compares the two spellings argument by argument; taken on sections (`x` itself as the
  value), it is compared by evaluating both glued twists, a deterministic timeout since Lean
  v4.36.
* **`AlgebraicGeometry.Scheme.affineOpens` and
  `Stacks.AlgebraicGeometry.RelativeProjMapDomain.AffineOpen` are the same subtype spelled two
  ways**, and the second is an `abbrev` while the first goes through a semireducible `def`.
  Reconciling them is cheap inside a statement and expensive when a proof term's type is matched
  against a goal, so each layer below uses **one** spelling throughout: the glueing layer the
  first, and the layer of `chartTwistIso` the second.
* **A rewrite whose pattern leaves the module of a component of `pullbackComp` or `pullbackCongr`
  to be inferred does not fire**, because `Stacks.AlgebraicGeometry.ProjTwistCompare.twistingSheaf`
  is not spelled at the type `(AlgebraicGeometry.Proj 𝒜).Modules` and the metavariable cannot be
  assigned without unfolding `AlgebraicGeometry.Proj`. The congruence cancellations below are
  therefore applied with the module supplied explicitly, and the sections they are used in make
  `AlgebraicGeometry.Proj` locally reducible at implicit transparency.
* **A congruence isomorphism's equation is passed as an argument rather than written
  `a.trans b.symm`.** With the composite equation spelled out in the statement, the rewrite has to
  solve the proof term `Eq.trans ?a (Eq.symm ?b)` by unification, and proof irrelevance discharges
  it without assigning the metavariables; the rewrite then fails on a pattern that is present.

## References

* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 00AL](https://stacks.math.columbia.edu/tag/00AL)
-/
