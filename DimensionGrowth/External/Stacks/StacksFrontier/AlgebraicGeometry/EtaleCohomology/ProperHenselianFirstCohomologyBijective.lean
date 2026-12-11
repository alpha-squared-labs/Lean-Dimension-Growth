/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.AffineAnalogProper.FiniteDirectImageEffacement
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FirstCohomologyKilling.FiniteEtaleCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperHenselianFirstCohomology
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianLimit
import StacksCore.Tactic.EgaSgaAttribute

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.FiniteEtaleLiftFirstCohomology

/-!
# First étale cohomology of a proper scheme over a henselian local ring

Let `A` be a henselian local ring, `f : X ⟶ Spec A` proper with closed fibre `X₀`, and `M` a
finite abelian group. This file proves [Stacks, Tag 0A5G]: restriction
`H¹(X, M) ⟶ H¹(X₀, M)` is bijective. A class on either side is the class of an `M`-torsor, a
torsor is represented by a scheme finite étale over the base (Stacks 03AJ, 03RV), and base change
to the closed fibre is an equivalence on finite étale covers (Stacks 0A48,
`AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing`). The
cohomological half of the argument is
`Stacks.EtaleCohomology.bijective_etaleCohomologyRestrictionMap_constantSheaf_one`.

The same argument gives surjectivity of restriction on `H¹(X, g_* M)` for `g : Y ⟶ X` finite,
the form in which Stacks 0A5G is used in the proof of Stacks 0A5H.

The argument uses Grothendieck existence in the form of this library's Stacks 0A48.

## Main results

* `Stacks.EtaleCohomology.exists_closedFibreInclusion_mem_of_isClosed` — every nonempty closed
  subset of a scheme universally closed over a local ring meets the closed fibre.
* `Stacks.EtaleCohomology.bijective_etaleConstantCohomologyRestriction_one_of_isProper` —
  [Stacks, Tag 0A5G].
* `Stacks.EtaleCohomology.surjective_etaleCohomologyRestrictionMap_directImage_closedFibre_one`
  — surjectivity of restriction on `H¹` of the pushforward of a finite constant sheaf along a
  finite morphism.

## Implementation notes

Coefficients are `AddCommGrpCat.{u + 1}`, `M` lives in `Type`, and `Ext` is taken in the
universe `u + 1`; these are the universes of the torsor description of `H¹`.

## References

* [Stacks Project, Tag 0A5G](https://stacks.math.columbia.edu/tag/0A5G)
* [Stacks Project, Tag 0A48](https://stacks.math.columbia.edu/tag/0A48)
* [Stacks Project, Tag 03AJ](https://stacks.math.columbia.edu/tag/03AJ)
* [Stacks Project, Tag 03RV](https://stacks.math.columbia.edu/tag/03RV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry

universe u

namespace Stacks.EtaleCohomology

/-! ### Stacks 0A48 along the closed fibre -/

/-- **Stacks 0A48 for the closed-fibre inclusion**: for `A` henselian local and `f` proper, base
change along `X₀ ⟶ X` is an equivalence on finite étale covers. -/
theorem isEquivalence_finiteEtaleBaseChange_closedFibreInclusion (A : Type u) [CommRing A]
    [HenselianLocalRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] :
    (finiteEtaleBaseChange (closedFibreInclusion A f)).IsEquivalence :=
  isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing A f

/-- **Stacks 0A48 for `Y ×_X X₀ ⟶ Y`**, for `X` proper over a henselian local ring `A` and
`f : Y ⟶ X` proper: `Y ×_X X₀` is the closed fibre of `Y` over `A`, by pasting of pullbacks, and
base change to the closed fibre of `Y` is an equivalence on finite étale covers. -/
@[sga "4 XII 5.9bis" "more general", sga "4½ Arcata 4.2.2" "more general"]
theorem isEquivalence_finiteEtaleBaseChange_pullback_fst_closedFibreInclusion
    (A : Type u) [CommRing A] [HenselianLocalRing A] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of A)) [IsProper p] (f : Y ⟶ X) [IsProper f] :
    (finiteEtaleBaseChange (pullback.fst f (closedFibreInclusion A p))).IsEquivalence := by
  have h : pullback.fst f (closedFibreInclusion A p) =
      (pullbackRightPullbackFstIso p (residueFieldPoint A) f).hom ≫
        closedFibreInclusion A (f ≫ p) :=
    (pullbackRightPullbackFstIso_hom_fst p (residueFieldPoint A) f).symm
  rw [h]
  exact isEquivalence_finiteEtaleBaseChange_isIso_comp
    (pullbackRightPullbackFstIso p (residueFieldPoint A) f).hom (closedFibreInclusion A (f ≫ p))
    (isEquivalence_finiteEtaleBaseChange_closedFibreInclusion A (f ≫ p))

/-! ### `H¹` of the pushforward of a finite constant sheaf along a finite morphism -/



/-! ### Stacks 0A5G -/

section FirstCohomology

attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

/-- **Restriction `H¹(X, f_* M) ⟶ H¹(X₀, (f_* M)|_{X₀})` to the closed fibre is surjective**, for
`X` proper over a henselian local ring `A`, `f : Y ⟶ X` finite and `M` a finite abelian group,
through Stacks 0A48 for `Y`. -/
theorem surjective_etaleCohomologyRestrictionMap_directImage_closedFibre_one
    (A : Type u) [CommRing A] [HenselianLocalRing A] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of A)) [IsProper p] (f : Y ⟶ X) [IsFinite f]
    (N : AddCommGrpCat.{u + 1}) [Finite N] :
    Function.Surjective (etaleCohomologyRestrictionMap.{u, 0, u + 1} (closedFibreInclusion A p)
      ((etaleAbelianDirectImage.{u, 0} f).obj
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj N)) 1) := by
  have := isEquivalence_finiteEtaleBaseChange_pullback_fst_closedFibreInclusion A p f
  exact surjective_etaleCohomologyRestrictionMap_directImage_constantSheaf_one
    (closedFibreInclusion A p) f
    (exists_pullback_fst_mem_of_isClosed _ (exists_closedFibreInclusion_mem_of_isClosed A p) f) N

/-- Composing degree-one `Ext`-classes with an isomorphism in degree zero is bijective. -/
private theorem bijective_comp_mk₀_hom {C : Type*} [Category C] [Abelian C] [HasExt.{u + 1} C]
    {P Y Z : C} (e : Y ≅ Z) :
    Function.Bijective fun z : Ext.{u + 1} P Y 1 => z.comp (Ext.mk₀ e.hom) (add_zero 1) :=
  ⟨fun x y h => by
    simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Ext.comp_mk₀_id] using congrArg (fun z => z.comp (Ext.mk₀ e.inv) (add_zero 1)) h,
   fun y => ⟨y.comp (Ext.mk₀ e.inv) (add_zero 1), by
    simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
      Ext.comp_mk₀_id]⟩⟩

/-- **The surjective half of [Stacks, Tag 0A5G]**: for `A` a henselian local ring, `X` proper over
`A` and `M` a finite abelian group, restriction `H¹(X, M) ⟶ H¹(X₀, M)` to the closed fibre is
surjective.

A class on `X₀` is the class of an `M`-torsor, which is represented by a scheme finite étale over
`X₀` ([Stacks, Tag 03AJ], [Stacks, Tag 03RV]); by Stacks 0A48 that scheme is the closed fibre of a
finite étale cover of `X`, and the class is the restriction of a boundary in the short exact
sequence attached to that cover
(`Stacks.EtaleCohomology.surjective_etaleCohomologyRestrictionMap_constantSheaf_one`). -/
@[sga "4 XII 5.5" "(ii), (iii)", sga "4 XII 5.9.0" "partial"]
theorem surjective_etaleConstantCohomologyRestriction_one_of_isProper
    (A : Type u) [CommRing A] [HenselianLocalRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] (M : Type) [AddCommGroup M] [Finite M] :
    Function.Surjective (etaleConstantCohomologyRestriction.{u, 0, u + 1} A f M 1) := by
  have := isEquivalence_finiteEtaleBaseChange_closedFibreInclusion A f
  have : Finite (AddCommGrpCat.of (ULift.{u + 1, 0} M)) := inferInstanceAs (Finite (ULift M))
  exact (bijective_comp_mk₀_hom _).2.comp
    (surjective_etaleCohomologyRestrictionMap_constantSheaf_one (closedFibreInclusion A f)
      (exists_closedFibreInclusion_mem_of_isClosed A f) (AddCommGrpCat.of (ULift.{u + 1, 0} M)))

/-- For `A` a henselian local ring, `X` proper over `A` and `M` a finite abelian group,
restriction `H¹(X, M) ⟶ H¹(X₀, M)` to the closed fibre is bijective.

Surjectivity is `surjective_etaleConstantCohomologyRestriction_one_of_isProper`. Injectivity
(`Stacks.EtaleCohomology.injective_etaleCohomologyRestrictionMap_constantSheaf_one`): a class on
`X` dies on a surjective finite étale cover `π`, hence is a boundary of a section of the quotient
`Q` of `M ⟶ π_* π⁻¹ M`; restriction to `X₀` is surjective on sections of `π_* π⁻¹ M` and injective
on sections of `Q`, both being finite locally constant and base change to `X₀` being fully faithful
on finite étale covers (Stacks 0A48). -/
@[stacks 0A5G]
theorem bijective_etaleConstantCohomologyRestriction_one_of_isProper
    (A : Type u) [CommRing A] [HenselianLocalRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] (M : Type) [AddCommGroup M] [Finite M] :
    Function.Bijective (etaleConstantCohomologyRestriction.{u, 0, u + 1} A f M 1) := by
  refine ⟨?_, surjective_etaleConstantCohomologyRestriction_one_of_isProper A f M⟩
  have := isEquivalence_finiteEtaleBaseChange_closedFibreInclusion A f
  have : Finite (AddCommGrpCat.of (ULift.{u + 1, 0} M)) := inferInstanceAs (Finite (ULift M))
  exact (bijective_comp_mk₀_hom _).1.comp
    (injective_etaleCohomologyRestrictionMap_constantSheaf_one (closedFibreInclusion A f)
      (AddCommGrpCat.of (ULift.{u + 1, 0} M)))

end FirstCohomology

end Stacks.EtaleCohomology

end
