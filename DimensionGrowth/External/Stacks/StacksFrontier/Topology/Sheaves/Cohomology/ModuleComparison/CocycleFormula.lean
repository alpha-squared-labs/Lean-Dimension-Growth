/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.AcyclicityAndBoundedBelow
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.CocycleFormulaInDegreeZero
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.ExactExtCocycles
public import StacksFrontier.Topology.Sheaves.Cohomology.ModulePushforwardComparison.ResolutionLevelFormula
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Stacks 01F1 part (1): the canonical comparison in every degree

Stacks 01F1 part (1) compares the cohomology over an open `U` of a sheaf of `R`-modules,
computed in modules and then forgotten, with the cohomology of the underlying abelian sheaf.
The clause *canonical comparison in every degree* says that the comparison carries the class of
a cocycle of an injective resolution `I` of the module sheaf to the class of its image under any
comparison `φ` of `I` with an injective resolution `J` of the underlying abelian sheaf.

`Stacks.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso_cocycles_of_hom_app_eq`
reduces that clause to one statement about the second factor of the comparison: the constructive
form of Stacks 03FD, `ModuleSheafCohomology.sectionsComparisonIso`, computed at `M` on a pair
`(I, J)` of injective resolutions by `φ`.  **This file proves that statement**, and so the
clause, unconditionally.

## Main results

* `sectionsDerivedComparison`, `sectionsDerivedComparison_fac` and
  `isIso_sectionsDerivedComparison`: the canonical map of Stacks 015M for the pair
  (forget the coefficient sheaf, sections over `U`), at a **general** sheaf of rings `R` on a
  topological space.  `Stacks.Cohomology.ModuleComparison.abelianSectionsComparison` is the same
  map for the structure sheaf of a ringed space; the acyclicity input
  `rightAcyclic_toSheaf_obj_of_injective` is already general, so nothing but the statement had to
  move.
* `sectionsTwoStepIso` and `sectionsTwoStepIso_hom_app_eq`: the degreewise isomorphism that
  invertible map assembles, and **its resolution-level formula** — the comparison is computed at
  `M` on *any* pair `(I, J)` of injective resolutions by *any* comparison `φ` extending the
  identity.  This is the part (1) analogue of
  `Stacks.Cohomology.ModulePushforwardComparison`'s
  `rightDerivedToSheafAbelianPushforwardIso_hom_app_eq`.
* `mapExactFunctor_extMk`: **the effect of `CategoryTheory.Abelian.Ext.mapExactFunctor` on a
  class presented by a cocycle of an injective resolution**, at a general exact functor of
  abelian categories.
* `extFunctorObjIsoRightDerived_succ_hom_app_comp` and
  `extFunctorObjIsoRightDerived_succ_π_comp`: **the resolution-level reading of
  `ModuleSheafCohomology.extFunctorObjIsoRightDerived` in positive degree**, for a left exact
  functor on any abelian category with `Ext` corepresented by an object.
* `comparisonIso_hom_app_succ_eq`: **the comparison of Stacks 03FD as a resolution-level formula
  in positive degree**, abstractly in the exact functor, the corepresented functor and the
  corepresentation data.  This is `comparisonIso_hom_eq_extMapComp` with both of its `Ext`
  identifications read on resolutions.
* `descOfExact` and `exists_mapResolutionComparison`: the comparison of the image of an injective
  resolution under an exact functor with an injective resolution of the image exists.  This is
  `CategoryTheory.InjectiveResolution.desc` with the source resolution weakened to a resolution
  by arbitrary objects.
* `sectionsComparisonIso_hom_app_succ_eq`: **the resolution-level formula for Stacks 03FD at
  sections over `U`**, on any pair of resolutions — the hypothesis of
  `rightDerivedSectionsForgetIso_cocycles_of_hom_app_eq`, discharged.
* `rightDerivedSectionsForgetIso_cocycles`: **Stacks 01F1 part (1), canonical comparison in every
  degree**, unconditionally.  This is the clause, and it carries the tag.
* `sectionsComparisonIso_eq_two_step_succ`: in positive degree the comparison of Stacks 03FD *is*
  the two-step comparison of Stacks 015M.  This discharges the hypothesis of
  `rightDerivedSectionsForgetIso_cocycles_of_eq_two_step_succ`.

## Implementation notes

Both comparisons being identified are canonical:

* `ModuleSheafCohomology.sectionsComparisonIso` is `ModuleSheafCohomology.comparisonIso`, the
  unique morphism of `δ`-functors normalized in degree zero
  (`ModuleSheafCohomology.comparisonIso_hom_eq`), where the `δ`-structure on both sides is
  transported from `Ext` along `ModuleSheafCohomology.extFunctorObjIsoRightDerived`;
* `sectionsTwoStepIso` is assembled from the units of the two bounded below right derived
  functors, and its `δ`-structure, if one wants one, is the one the long exact sequence of
  `D⁺` induces through
  `Stacks.Cohomology.HigherDirectImagePresheaf.derivedPlusToStandard`.

In degree zero they agree: `sectionsForgetIso_zero_eq` normalizes the first and
`Stacks.Cohomology.ModuleComparison.rightDerivedFunctorPlus_sections_forget_iso_unit` the
second.  In positive degree the first is `DeltaFunctor.IsUniversal.isoOfIso`, built by effacement
induction, and `comparisonIso_hom_eq_extMapComp` is what replaces that construction by a formula:
the `Ext`-level map `e ↦ Ext.mk₀ b ∘ F(e)`, conjugated by the two identifications of `Ext` with
right derived functors.  Turning that formula into a statement about cocycles needs two readings,
both supplied here:

* `mapExactFunctor_extMk`, the effect of `Ext.mapExactFunctor` on `extMk`.  Mathlib has
  `CategoryTheory.InjectiveResolution.mk₀_comp_extMk` and
  `CategoryTheory.Abelian.Ext.mapExactFunctor_mk₀`, `_comp` and `_extClass`, but nothing applying
  `Ext.mapExactFunctor` to `extMk`, and the image of an injective resolution under
  `SheafOfModules.toSheaf` is a resolution by `Ext`-acyclic objects rather than by injectives, so
  `CategoryTheory.InjectiveResolution.extEquivCohomologyClass` does not apply to it; the proof
  goes through the quasi-isomorphism `F.map I.ι'` in the localized category instead, with the
  comparison `resolutionCochainMap` of the image of `I.cochainComplex` with `J.cochainComplex`
  supplied by `ComplexShape.Embedding.liftExtend`;
* `extFunctorObjIsoRightDerived_succ_π_comp`, the reading of
  `ModuleSheafCohomology.extFunctorObjIsoRightDerived` itself.  In positive degree that
  isomorphism is `ModuleSheafCohomology.rightDerivedCoyonedaSuccIso` on the **chosen**
  resolution, transported along the corepresentation by `ModuleSheafCohomology.rightDerivedIso`,
  and the three factors of `ModuleSheafCohomology.rightDerivedCoyonedaSuccIso_app` are collapsed
  by `CategoryTheory.ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom`, by
  `homologyπ_comp_homologyFunctorIso'_hom_app` and by
  `CategoryTheory.InjectiveResolution.rightDerived_app_eq`.

Composing the two readings is `comparisonIso_hom_app_succ_eq`; the cocycle transport it produces
is `extCocycleComp`, and `extCocycleComp_comp_cyclesMap` identifies it with `φ` on cycles.  That
last identification uses only naturality **inside the abelian category of module sheaves** — of
the corepresentation `β` at the cocycle, evaluated at the identity, and of `α.inv` at `φ`.  In
particular no naturality of `ModuleSheafCohomology.tensorSheafHomIso` in the abelian presheaf is
needed, so the visibility cascade that the docstring of
`StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparisonDef` warns of is not
reopened.

`comparisonIso_hom_app_succ_eq` is stated on the pair of *chosen* resolutions, which is where
`ModuleSheafCohomology.rightDerivedCoyonedaSuccIso` lives; `sectionsComparisonIso_hom_app_succ_eq`
moves it to an arbitrary pair at no cost, because `sectionsTwoStepIso_hom_app_eq` already says
that the right-hand side is the same for every pair.

The theorems `rightDerivedSectionsForgetIso_cocycles_of_eq_two_step` and its `_succ` variant are
kept: they are the conditional forms of the clause, and their hypothesis is now discharged by
`sectionsComparisonIso_eq_two_step_succ`.  They remain untagged — a clause tag must not sit on a
statement carrying its own content as a hypothesis — and the tag sits on
`rightDerivedSectionsForgetIso_cocycles`.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.HigherDirectImagePresheaf
open Stacks.Cohomology.ModulePushforwardComparison

universe u

namespace Stacks.Cohomology.ModuleComparison

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance] ModuleSheafCohomology.toSheaf_preservesFiniteColimits

/-! ### `Ext` on a pair of resolutions across an exact functor

This section closes the first of the two inputs listed in the implementation notes above: the
effect of `CategoryTheory.Abelian.Ext.mapExactFunctor` on a class presented by a cocycle of an
injective resolution.  Everything here is general — an exact functor `F : B ⥤ A` of abelian
categories, an injective resolution `I` of `Z` in `B`, an injective resolution `J` of `F.obj Z`
in `A`, and a comparison `φ` of the image of `I` with `J` extending the identity.

Nothing in the argument leaves the category of cochain complexes except the localization
bookkeeping: an `Ext`-class presented as `I.extMk t` is, by definition, the class of the
cocycle `t` composed with the formal inverse of the quasi-isomorphism `I.ι'`, so transporting it
along `F` is `CategoryTheory.LocalizerMorphism.smallShiftedHomMap` applied to a composite, which
splits by `smallShiftedHomMap_comp`, `smallShiftedHomMap_mk` and `smallShiftedHomMap_mk₀Inv`.
What is left is an identity between honest morphisms of cochain complexes, and that is
`equivHomShift_symm_extMkCocycle_comp`. -/

section ExtReading

open CategoryTheory.Abelian ModuleSheafCohomology

universe v uA uB

section CocycleTransport

variable {A : Type uA} [Category.{v} A] [Abelian A] [HasExt.{v} A] [HasInjectiveResolutions A]
  {B : Type uB} [Category.{v} B] [Abelian B] [HasExt.{v} B] [HasInjectiveResolutions B]
  (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

variable (G : A ⥤ Ab.{v}) [G.Additive] [PreservesFiniteLimits G]
  (X : A) (α : G ≅ preadditiveCoyoneda.obj (op X)) (Y : B)
  (β : preadditiveCoyoneda.obj (op Y) ≅ F ⋙ preadditiveCoyoneda.obj (op X))

omit [HasInjectiveResolutions A] [HasInjectiveResolutions B] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G] in
/-- **The cocycle transport is the corepresentation applied to the comparison of resolutions.**
Reading both sides through the inclusions of the cocycles, the transport `extCocycleComp` becomes
the degree `n + 1` component of the chain map `φ` composed with the corepresentation.

Only two naturalities are used, and both are naturality in the abelian category `B`: that of `β`
at the cocycle `t`, evaluated at the identity of `Y` — which is what recovers `β` from
`ModuleSheafCohomology.compUnit` — and that of `α.inv` at `φ.f (n + 1)`.  Naturality of
`ModuleSheafCohomology.tensorSheafHomIso` in the abelian presheaf is *not* needed. -/
lemma extCocycleComp_comp_i {Z : B} (I : InjectiveResolution Z)
    (J : InjectiveResolution (F.obj Z))
    (φ : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (n : ℕ) :
    AddCommGrpCat.ofHom (extCocycleComp F I J φ (compUnit F X Y β) n) ≫
        (extLeftHomologyData J X n).i ≫ α.inv.app (J.cocomplex.X (n + 1)) =
      (extLeftHomologyData I Y n).i ≫
        (compCorepresentation F G X α Y β).inv.app (I.cocomplex.X (n + 1)) ≫
          G.map (φ.f (n + 1)) := by
  ext t
  have hβ : β.hom.app (I.cocomplex.X (n + 1)) (t.val : Y ⟶ I.cocomplex.X (n + 1)) =
      compUnit F X Y β ≫ F.map (t.val : Y ⟶ I.cocomplex.X (n + 1)) :=
    (congrArg (fun u : Y ⟶ I.cocomplex.X (n + 1) =>
          β.hom.app (I.cocomplex.X (n + 1)) u)
        (Category.id_comp (t.val : Y ⟶ I.cocomplex.X (n + 1)))).symm.trans
      (NatTrans.naturality_apply β.hom (t.val : Y ⟶ I.cocomplex.X (n + 1)) (𝟙 Y))
  have hα : ∀ u : X ⟶ F.obj (I.cocomplex.X (n + 1)),
      α.inv.app (J.cocomplex.X (n + 1)) (u ≫ φ.f (n + 1)) =
        G.map (φ.f (n + 1)) (α.inv.app (F.obj (I.cocomplex.X (n + 1))) u) := fun u =>
    NatTrans.naturality_apply α.inv (φ.f (n + 1)) u
  change α.inv.app (J.cocomplex.X (n + 1))
      (compUnit F X Y β ≫ F.map (t.val : Y ⟶ I.cocomplex.X (n + 1)) ≫ φ.f (n + 1)) =
    G.map (φ.f (n + 1))
      (α.inv.app (F.obj (I.cocomplex.X (n + 1)))
        (β.hom.app (I.cocomplex.X (n + 1)) (t.val : Y ⟶ I.cocomplex.X (n + 1))))
  rw [hβ, ← hα]
  exact congrArg (fun u : X ⟶ J.cocomplex.X (n + 1) => α.inv.app (J.cocomplex.X (n + 1)) u)
    (Category.assoc (compUnit F X Y β) (F.map (t.val : Y ⟶ I.cocomplex.X (n + 1)))
      (φ.f (n + 1))).symm

omit [HasInjectiveResolutions A] [HasInjectiveResolutions B] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [PreservesFiniteLimits G] in
/-- **The cocycle transport on cycles.**  `extCocycleComp_comp_i`, read on the cycles of the two
complexes rather than through the inclusions of the cocycles.  The inclusion of the cycles is a
monomorphism, so this is that lemma together with the compatibility of
`HomologicalComplex.cyclesMap`, `HomologicalComplex.cyclesIsoSc'` and
`CategoryTheory.ShortComplex.LeftHomologyData.cyclesIso` with those inclusions. -/
lemma extCocycleComp_comp_cyclesMap {Z : B} (I : InjectiveResolution Z)
    (J : InjectiveResolution (F.obj Z))
    (φ : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (n : ℕ) (hi : (ComplexShape.up ℕ).prev (n + 1) = n)
    (hk : (ComplexShape.up ℕ).next (n + 1) = n + 2) :
    AddCommGrpCat.ofHom (extCocycleComp F I J φ (compUnit F X Y β) n) ≫
        ((extLeftHomologyData J X n).cyclesIso.inv ≫
        ((((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          J.cocomplex).cyclesIsoSc' n (n + 1) (n + 2) hi hk).inv ≫
        HomologicalComplex.cyclesMap
          ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℕ)).app J.cocomplex) (n + 1)) =
      (extLeftHomologyData I Y n).cyclesIso.inv ≫
        ((((preadditiveCoyoneda.obj (op Y)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          I.cocomplex).cyclesIsoSc' n (n + 1) (n + 2) hi hk).inv ≫
        HomologicalComplex.cyclesMap
          ((NatTrans.mapHomologicalComplex (compCorepresentation F G X α Y β).inv
            (ComplexShape.up ℕ)).app I.cocomplex) (n + 1) ≫
        HomologicalComplex.cyclesMap
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) (n + 1) :=
  extReadingMono _ _ _ (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).iCycles
      (n + 1)) _ _
    (extReadingCollapse3 _ _ _ _ _ _ _ _
      (HomologicalComplex.cyclesMap_i
        ((NatTrans.mapHomologicalComplex α.inv (ComplexShape.up ℕ)).app J.cocomplex) (n + 1))
      (HomologicalComplex.cyclesIsoSc'_inv_iCycles _ n (n + 1) (n + 2) hi hk)
      (ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles
        (extLeftHomologyData J X n)))
    (extReadingCollapse4 _ _ _ _ _ _ _ _ _ _ _
      (HomologicalComplex.cyclesMap_i
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) (n + 1))
      (HomologicalComplex.cyclesMap_i
        ((NatTrans.mapHomologicalComplex (compCorepresentation F G X α Y β).inv
          (ComplexShape.up ℕ)).app I.cocomplex) (n + 1))
      (HomologicalComplex.cyclesIsoSc'_inv_iCycles _ n (n + 1) (n + 2) hi hk)
      (ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles
        (extLeftHomologyData I Y n)))
    (extCocycleComp_comp_i F G X α Y β I J φ n)

variable [EnoughInjectives B]

/-- **The comparison of Stacks 03FD as a resolution-level formula, in positive degree.**  Given a
comparison `φ` of the image under `F` of the chosen injective resolution of `M` with the chosen
injective resolution of `F.obj M`, extending the identity, the component at `M` of
`ModuleSheafCohomology.comparisonIso` in degree `n + 1` is computed on that pair by `φ`.

This is `comparisonIso_hom_eq_extMapComp` — the `Ext`-level formula — read through
`extFunctorObjIsoRightDerived_succ_π_comp` on both sides, with `extMapComp_π` for the effect of
the `Ext`-level map on a class presented by a cocycle and `extCocycleComp_comp_cyclesMap` for the
compatibility of the resulting cocycle transport with `φ`.  Degree zero is not covered and does
not need to be: there the comparison is `ModuleSheafCohomology.degreeZeroIso`. -/
theorem comparisonIso_hom_app_succ_eq
    (h : ∀ (I : B) [Injective I] (m : ℕ) (e : Ext.{v} X (F.obj I) (m + 1)), e = 0)
    (n : ℕ) (M : B)
    (φ : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution M).cocomplex ⟶ (injectiveResolution (F.obj M)).cocomplex)
    (hφ : F.map ((injectiveResolution M).ι.f 0) ≫ φ.f 0 =
      (injectiveResolution (F.obj M)).ι.f 0) :
    (comparisonIso F G X α Y β h (n + 1)).hom.app M =
      ((injectiveResolution M).isoRightDerivedObj (F ⋙ G) (n + 1)).hom ≫
        (G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor Ab.{v} (ComplexShape.up ℕ) (n + 1)).map φ ≫
        ((injectiveResolution (F.obj M)).isoRightDerivedObj G (n + 1)).inv := by
  have hi : (ComplexShape.up ℕ).prev (n + 1) = n := by simp
  have hk : (ComplexShape.up ℕ).next (n + 1) = n + 2 := by simp
  exact extReadingAssemble
    (extLeftHomologyData (injectiveResolution M) Y n).π
    ((extFunctorObjIsoRightDerived (F ⋙ G) Y
      (compCorepresentation F G X α Y β) (n + 1)).hom.app M)
    _
    ((extFunctorObjIsoRightDerived (F ⋙ G) Y
      (compCorepresentation F G X α Y β) (n + 1)).inv.app M)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    inferInstance
    (NatTrans.congr_app (comparisonIso_hom_eq_extMapComp F G X α Y β h (n + 1)) M)
    ((extFunctorObjIsoRightDerived (F ⋙ G) Y
      (compCorepresentation F G X α Y β) (n + 1)).hom_inv_id_app M)
    ((extFunctorObjIsoRightDerived (F ⋙ G) Y
      (compCorepresentation F G X α Y β) (n + 1)).inv_hom_id_app M)
    (extMapComp_π F (injectiveResolution M) (injectiveResolution (F.obj M)) φ hφ
      (compUnit F X Y β) n)
    (extFunctorObjIsoRightDerived_succ_π_comp G X α (F.obj M) n hi hk)
    (extFunctorObjIsoRightDerived_succ_π_comp (F ⋙ G) Y
      (compCorepresentation F G X α Y β) M n hi hk)
    (Iso.inv_hom_id _)
    (HomologicalComplex.homologyπ_naturality
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) (n + 1))
    (extCocycleComp_comp_cyclesMap F G X α Y β (injectiveResolution M)
      (injectiveResolution (F.obj M)) φ n hi hk)

end CocycleTransport

end ExtReading

/-! ### A comparison of the image of an injective resolution with an injective resolution

`CategoryTheory.InjectiveResolution.desc` descends a morphism to a cochain map between injective
resolutions; of the *source* resolution it uses only the exactness of the complex and the
monomorphism out of the resolved object.  This section records the construction with the source
weakened accordingly, so that it applies to the image of an injective resolution under an exact
functor — a resolution by `Ext`-acyclic objects, not by injectives — and reads off the existence
of the comparison `φ` that the resolution-level formulas quantify over.

Nothing here is new mathematics: it is `CategoryTheory.InjectiveResolution.descFZero`,
`descFOne` and `descFSucc` with `InjectiveResolution.exact₀` and
`InjectiveResolution.exact_succ` replaced by hypotheses, assembled by
`CochainComplex.mkHom`. -/

section Space

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)

/-- Sections over the open `U`, as a functor on abelian sheaves.  A reducible abbreviation for
the functor that both sides of the comparison of Stacks 01F1 part (1) derive. -/
abbrev sectionsOver :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)

/-- The unit of the bounded below right derived functor of the forgetful functor to abelian
sheaves is invertible, because that functor is exact.  Recorded as a lemma so that it can be
made a local instance: the statements below mention `singleFunctorPlusRightDerivedIso`, whose
elaboration needs it. -/
theorem isIso_toSheaf_rightDerivedFunctorPlusUnit' :
    IsIso (SheafOfModules.toSheaf R).rightDerivedFunctorPlusUnith :=
  Stacks.Cohomology.HigherDirectImage.isIso_rightDerivedFunctorPlusUnit _

attribute [local instance] isIso_toSheaf_rightDerivedFunctorPlusUnit'

/-- **The canonical map of Stacks 015M for forgetting the coefficient sheaf followed by sections
over `U`**, at a general sheaf of rings on a topological space.  It is the descent of
`Stacks.Cohomology.ModulePushforwardComparison.derivedCompositionUnitOf` along the unit of the
right derived functor of the composite. -/
def sectionsDerivedComparison :
    (SheafOfModules.toSheaf R ⋙ sectionsOver U).rightDerivedFunctorPlus ⟶
      (SheafOfModules.toSheaf R).rightDerivedFunctorPlus ⋙
        (sectionsOver U).rightDerivedFunctorPlus :=
  Functor.rightDerivedDesc _
    (SheafOfModules.toSheaf R ⋙ sectionsOver U).rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso (SheafOfModules.{u} R)) _
    (derivedCompositionUnitOf (SheafOfModules.toSheaf R) (sectionsOver U))

/-- The equation characterizing `sectionsDerivedComparison`: it intertwines the unit of the
right derived functor of the composite with the composite unit of Stacks 05T2. -/
theorem sectionsDerivedComparison_fac :
    (SheafOfModules.toSheaf R ⋙ sectionsOver U).rightDerivedFunctorPlusUnith ≫
        Functor.whiskerLeft DerivedCategory.Plus.Qh (sectionsDerivedComparison R U) =
      derivedCompositionUnitOf (SheafOfModules.toSheaf R) (sectionsOver U) :=
  Functor.rightDerived_fac _ _ _ _ _

/-- **Stacks 015M for sections over `U`.**  The canonical map is invertible, because the
underlying abelian sheaf of an injective sheaf of modules is right acyclic for sections over `U`
(`rightAcyclic_toSheaf_obj_of_injective`, the acyclicity input of Tag 03FD). -/
instance isIso_sectionsDerivedComparison : IsIso (sectionsDerivedComparison R U) :=
  (Functor.isIso_iff_rightAcyclic_obj_injective (SheafOfModules.toSheaf R) (sectionsOver U)
      (sectionsDerivedComparison R U) (sectionsDerivedComparison_fac R U)).2
    fun I hI => rightAcyclic_toSheaf_obj_of_injective (Opens.grothendieckTopology X) U R I hI

/-- **The two-step comparison of Stacks 01F1 part (1), degreewise.**  The isomorphism of
right derived functors that the invertible map of Stacks 015M assembles, in the shape that
`Stacks.Cohomology.ModulePushforwardComparison.derivedPlusToStandard_trans_hom_app_eq`
computes. -/
def sectionsTwoStepIso (n : ℕ) :
    (SheafOfModules.toSheaf R ⋙ sectionsOver U).rightDerived n ≅
      SheafOfModules.toSheaf R ⋙ (sectionsOver U).rightDerived n :=
  (derivedPlusToStandard (SheafOfModules.toSheaf R ⋙ sectionsOver U) n).symm ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor (SheafOfModules.{u} R) 0)
      (Functor.isoWhiskerRight (asIso (sectionsDerivedComparison R U))
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} (n : ℤ))) ≪≫
    Functor.isoWhiskerRight (singleFunctorPlusRightDerivedIso (SheafOfModules.toSheaf R))
      ((sectionsOver U).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} (n : ℤ)) ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.toSheaf R) (derivedPlusToStandard (sectionsOver U) n)

/-- **The resolution-level formula for the two-step comparison of Stacks 01F1 part (1).**  The
comparison is computed at `M` on any pair of injective resolutions `(I, J)` by any comparison
`φ` of resolutions extending the identity of the underlying abelian sheaf.

This is `derivedPlusToStandard_trans_hom_app_eq`, which is abstract in the pair of functors,
instantiated at the forgetful functor and sections over `U`; the characterizing equation of the
comparison is `sectionsDerivedComparison_fac`. -/
theorem sectionsTwoStepIso_hom_app_eq (n : ℕ) (M : SheafOfModules.{u} R)
    (I : InjectiveResolution M)
    (J : InjectiveResolution ((SheafOfModules.toSheaf R).obj M))
    (φ : ((SheafOfModules.toSheaf R).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (hφ : (SheafOfModules.toSheaf R).map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) :
    (sectionsTwoStepIso R U n).hom.app M =
      (I.isoRightDerivedObj (SheafOfModules.toSheaf R ⋙ sectionsOver U) n).hom ≫
        ((sectionsOver U).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n).map φ ≫
        (J.isoRightDerivedObj (sectionsOver U) n).inv :=
  derivedPlusToStandard_trans_hom_app_eq (SheafOfModules.toSheaf R) (sectionsOver U)
    (sectionsDerivedComparison R U) (sectionsDerivedComparison_fac R U) n I J φ hφ

/-- The augmentation of `I'` followed by degree zero of the comparison `desc (𝟙 Z) I I'` is the
augmentation of `I`. -/
private theorem desc_id_comp_ι_f_zero {C : Type*} [Category C] [Abelian C] {Z : C}
    (I I' : InjectiveResolution Z) : I'.ι.f 0 ≫ (InjectiveResolution.desc (𝟙 Z) I I').f 0 =
      I.ι.f 0 :=
  (InjectiveResolution.desc_commutes_zero _ I I').trans (Category.id_comp _)

/-- **The resolution-level formula for the comparison of Stacks 03FD, in positive degree.**  The
constructive Stacks 03FD isomorphism `ModuleSheafCohomology.sectionsComparisonIso` is computed at
`M` on *any* pair `(I, J)` of injective resolutions by *any* comparison `φ` of resolutions
extending the identity.  This is the hypothesis `hΞ` of
`rightDerivedSectionsForgetIso_cocycles_of_hom_app_eq`, discharged.

`comparisonIso_hom_app_succ_eq` proves it on the pair of *chosen* resolutions, for a comparison
of those built from `φ` by `CategoryTheory.InjectiveResolution.desc` on both sides.  Transporting
to the given pair costs nothing extra: `sectionsTwoStepIso_hom_app_eq` already says that the
right-hand side is the same for every pair, being the two-step comparison in all cases. -/
theorem sectionsComparisonIso_hom_app_succ_eq (n : ℕ) (M : SheafOfModules.{u} R)
    (I : InjectiveResolution M)
    (J : InjectiveResolution ((SheafOfModules.toSheaf R).obj M))
    (φ : ((SheafOfModules.toSheaf R).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (hφ : (SheafOfModules.toSheaf R).map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) :
    (ModuleSheafCohomology.sectionsComparisonIso
        (Opens.grothendieckTopology X) R U (n + 1)).hom.app M =
      (I.isoRightDerivedObj (SheafOfModules.toSheaf R ⋙ sectionsOver U) (n + 1)).hom ≫
        ((sectionsOver U).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor AddCommGrpCat.{u}
            (ComplexShape.up ℕ) (n + 1)).map φ ≫
        (J.isoRightDerivedObj (sectionsOver U) (n + 1)).inv := by
  obtain ⟨ψ, hψ⟩ :
      ∃ ψ : ((SheafOfModules.toSheaf R).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (injectiveResolution M).cocomplex ⟶
          (injectiveResolution ((SheafOfModules.toSheaf R).obj M)).cocomplex,
        (SheafOfModules.toSheaf R).map ((injectiveResolution M).ι.f 0) ≫ ψ.f 0 =
          (injectiveResolution ((SheafOfModules.toSheaf R).obj M)).ι.f 0 := by
    refine ⟨((SheafOfModules.toSheaf R).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (InjectiveResolution.desc (𝟙 M) I (injectiveResolution M)) ≫ φ ≫
      InjectiveResolution.desc (𝟙 ((SheafOfModules.toSheaf R).obj M))
        (injectiveResolution ((SheafOfModules.toSheaf R).obj M)) J, ?_⟩
    change (SheafOfModules.toSheaf R).map ((injectiveResolution M).ι.f 0) ≫
        (SheafOfModules.toSheaf R).map
            ((InjectiveResolution.desc (𝟙 M) I (injectiveResolution M)).f 0) ≫
          φ.f 0 ≫ (InjectiveResolution.desc (𝟙 ((SheafOfModules.toSheaf R).obj M))
            (injectiveResolution ((SheafOfModules.toSheaf R).obj M)) J).f 0 = _
    rw [← CategoryTheory.Functor.map_comp_assoc, desc_id_comp_ι_f_zero I (injectiveResolution M),
      ← Category.assoc ((SheafOfModules.toSheaf R).map (I.ι.f 0)) (φ.f 0) _, hφ]
    exact desc_id_comp_ι_f_zero _ _
  exact (comparisonIso_hom_app_succ_eq _ _ _ _ _ _ _ n M ψ hψ).trans
    ((sectionsTwoStepIso_hom_app_eq R U (n + 1) M (injectiveResolution M)
        (injectiveResolution ((SheafOfModules.toSheaf R).obj M)) ψ hψ).symm.trans
      (sectionsTwoStepIso_hom_app_eq R U (n + 1) M I J φ hφ))

/-- **Stacks 01F1, part (1), canonical comparison in every degree.**  In every degree the
comparison sends a cocycle to the same cocycle in an abelian injective resolution, for any
comparison `φ` of resolutions extending the identity and any induced map `c` on cocycles.

Degree zero is `rightDerivedSectionsForgetIso_cocycles_zero`; in positive degree this is
`rightDerivedSectionsForgetIso_cocycles_of_hom_app_eq` with its hypothesis discharged by
`sectionsComparisonIso_hom_app_succ_eq`. -/
@[stacks 01F1 "part (1), canonical comparison in every degree"]
theorem rightDerivedSectionsForgetIso_cocycles (n : ℕ) (M : SheafOfModules.{u} R)
    (I : InjectiveResolution M)
    (J : InjectiveResolution ((SheafOfModules.toSheaf R).obj M))
    (φ : ((SheafOfModules.toSheaf R).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (hφ : (SheafOfModules.toSheaf R).map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) :
    let E := SheafOfModules.evaluation R (op U)
    let G := forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u}
    let A := (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)
    let K := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    let L := (A.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
    ∀ (c : G.obj (K.cycles n) ⟶ L.cycles n)
      (_ : c ≫ L.iCycles n = G.map (K.iCycles n) ≫ A.map (φ.f n)),
      G.map (K.homologyπ n ≫ (I.isoRightDerivedObj E n).inv) ≫
          (rightDerivedSectionsForgetIso R U n).hom.app M ≫
          (J.isoRightDerivedObj A n).hom =
        c ≫ L.homologyπ n := by
  cases n with
  | zero => exact rightDerivedSectionsForgetIso_cocycles_zero R U M I J φ hφ
  | succ m =>
      exact rightDerivedSectionsForgetIso_cocycles_of_hom_app_eq R U (m + 1) M I J φ hφ
        (sectionsComparisonIso_hom_app_succ_eq R U m M I J φ hφ)

/-- **The comparison of Stacks 03FD *is* the two-step comparison of Stacks 015M, in positive
degree.**  Both sides are canonical — the first is the unique morphism of `δ`-functors normalized
in degree zero, the second is assembled from the units of the two bounded below right derived
functors — and this identifies them.  It is the hypothesis of
`rightDerivedSectionsForgetIso_cocycles_of_eq_two_step_succ`, discharged.

Two isomorphisms of functors agree as soon as their components do, and at each `M` both are
computed on one and the same pair of resolutions: `sectionsComparisonIso_hom_app_succ_eq` for the
first and `sectionsTwoStepIso_hom_app_eq` for the second.  The pair is the chosen one and the
comparison of resolutions is the one `exists_mapResolutionComparison` produces. -/
theorem sectionsComparisonIso_eq_two_step_succ (n : ℕ) :
    ModuleSheafCohomology.sectionsComparisonIso (Opens.grothendieckTopology X) R U (n + 1) =
      sectionsTwoStepIso R U (n + 1) := by
  refine Iso.ext (NatTrans.ext (funext fun M => ?_))
  obtain ⟨φ, hφ⟩ := exists_mapResolutionComparison (SheafOfModules.toSheaf R)
    (injectiveResolution M) (injectiveResolution ((SheafOfModules.toSheaf R).obj M))
  exact (sectionsComparisonIso_hom_app_succ_eq R U n M (injectiveResolution M)
      (injectiveResolution ((SheafOfModules.toSheaf R).obj M)) φ hφ).trans
    (sectionsTwoStepIso_hom_app_eq R U (n + 1) M (injectiveResolution M)
      (injectiveResolution ((SheafOfModules.toSheaf R).obj M)) φ hφ).symm

/-- **Stacks 01F1, part (1), canonical comparison in every degree, granted that the comparison
of Stacks 03FD is the two-step comparison of Stacks 015M.**  In every degree the comparison
sends a cocycle to the same cocycle in an abelian injective resolution, for any comparison `φ`
of resolutions extending the identity and any induced map `c` on cocycles.

The hypothesis `hΞ` identifies two named isomorphisms and says nothing about cocycles; what it
costs is discussed in the implementation notes of this file.  Granted it, the clause follows
from `sectionsTwoStepIso_hom_app_eq` through
`rightDerivedSectionsForgetIso_cocycles_of_hom_app_eq`. -/
theorem rightDerivedSectionsForgetIso_cocycles_of_eq_two_step (n : ℕ)
    (hΞ : ModuleSheafCohomology.sectionsComparisonIso
      (Opens.grothendieckTopology X) R U n = sectionsTwoStepIso R U n)
    (M : SheafOfModules.{u} R)
    (I : InjectiveResolution M)
    (J : InjectiveResolution ((SheafOfModules.toSheaf R).obj M))
    (φ : ((SheafOfModules.toSheaf R).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (hφ : (SheafOfModules.toSheaf R).map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) :
    let E := SheafOfModules.evaluation R (op U)
    let G := forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u}
    let A := (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)
    let K := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    let L := (A.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
    ∀ (c : G.obj (K.cycles n) ⟶ L.cycles n)
      (_ : c ≫ L.iCycles n = G.map (K.iCycles n) ≫ A.map (φ.f n)),
      G.map (K.homologyπ n ≫ (I.isoRightDerivedObj E n).inv) ≫
          (rightDerivedSectionsForgetIso R U n).hom.app M ≫
          (J.isoRightDerivedObj A n).hom =
        c ≫ L.homologyπ n := by
  refine rightDerivedSectionsForgetIso_cocycles_of_hom_app_eq R U n M I J φ hφ ?_
  rw [hΞ]
  exact sectionsTwoStepIso_hom_app_eq R U n M I J φ hφ

/-- **Stacks 01F1, part (1), canonical comparison in every degree, granted the identification
of the two comparisons in positive degree only.**  Degree zero is unconditional — it is
`rightDerivedSectionsForgetIso_cocycles_zero` — so the identification of
`ModuleSheafCohomology.sectionsComparisonIso` with `sectionsTwoStepIso` is owed only in positive
degree, which is exactly where the first is built by effacement induction and has no formula. -/
theorem rightDerivedSectionsForgetIso_cocycles_of_eq_two_step_succ
    (hΞ : ∀ m : ℕ, ModuleSheafCohomology.sectionsComparisonIso
      (Opens.grothendieckTopology X) R U (m + 1) = sectionsTwoStepIso R U (m + 1))
    (n : ℕ) (M : SheafOfModules.{u} R)
    (I : InjectiveResolution M)
    (J : InjectiveResolution ((SheafOfModules.toSheaf R).obj M))
    (φ : ((SheafOfModules.toSheaf R).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex ⟶ J.cocomplex)
    (hφ : (SheafOfModules.toSheaf R).map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0) :
    let E := SheafOfModules.evaluation R (op U)
    let G := forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u}
    let A := (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)
    let K := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
    let L := (A.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex
    ∀ (c : G.obj (K.cycles n) ⟶ L.cycles n)
      (_ : c ≫ L.iCycles n = G.map (K.iCycles n) ≫ A.map (φ.f n)),
      G.map (K.homologyπ n ≫ (I.isoRightDerivedObj E n).inv) ≫
          (rightDerivedSectionsForgetIso R U n).hom.app M ≫
          (J.isoRightDerivedObj A n).hom =
        c ≫ L.homologyπ n := by
  cases n with
  | zero => exact rightDerivedSectionsForgetIso_cocycles_zero R U M I J φ hφ
  | succ m =>
      exact rightDerivedSectionsForgetIso_cocycles_of_eq_two_step R U (m + 1) (hΞ m) M I J φ hφ

end Space

end Stacks.Cohomology.ModuleComparison

end
