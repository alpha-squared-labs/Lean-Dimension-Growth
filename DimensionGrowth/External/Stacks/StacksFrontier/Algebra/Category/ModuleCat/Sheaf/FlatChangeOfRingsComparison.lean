module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatChangeOfRings
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposModules

/-!
# Extension of scalars of Stacks 03CZ, compared with the one of Stacks 05V4

Let `f : O₁ ⟶ O₂` be a morphism of sheaves of commutative rings on a site. Two extensions of
scalars along `f` are in use: `Stacks.Sheaves.RingedToposModules.extendScalars`, the left adjoint
of Stacks 03CZ from which the pullback of sheaves of modules along a morphism of ringed topoi is
built, and `Stacks.FlatChangeOfRings.extendScalars`, the one Stacks 05V4 and Stacks 03EX are proved
for. Both are the sectionwise tensor product `O₂ ⊗_{O₁} -` of Stacks 03CU followed by
sheafification: the first by the sealed `Stacks.SheafOfModules.Tensor.sheafification`, the second
by Mathlib's `PresheafOfModules.sheafification`. This file states their comparison once, at the
spelling of the sheaves of rings that `Stacks.FlatChangeOfRings` uses.

## Main definitions

* `Stacks.Sheaves.RingedToposModules.extendScalarsIsoFlatExtendScalars`: the comparison, which is
  `Stacks.Sheaves.RingedToposModules.extendScalarsIsoSheafification` at `f`.

## Main results

* `Stacks.Sheaves.RingedToposModules.extendScalarsIsoFlatExtendScalars_hom_app_unit` and
  `extendScalarsIsoFlatExtendScalars_inv_app_unit`: on local sections, the comparison exchanges
  the unit of the sealed sheafification with `Stacks.FlatChangeOfRings.toExtendScalarsVal`, the
  unit of Mathlib's.
* `Stacks.Sheaves.RingedToposModules.homEquiv_extendScalarsIsoFlatExtendScalars_hom_app`: the
  transpose of the comparison along Stacks 03CZ is the unit of
  `Stacks.FlatChangeOfRings.extendScalarsAdjunction`.

## References

* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 05V4](https://stacks.math.columbia.edu/tag/05V4)
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace Stacks.Sheaves.RingedToposModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {O₁ O₂ : Sheaf J CommRingCat.{w}} (f : O₁ ⟶ O₂)

/-- **Extension of scalars of Stacks 03CZ, compared with the one of Stacks 05V4.** The first,
`extendScalars J f.hom _ _`, ends in the sealed sheafification and the second,
`Stacks.FlatChangeOfRings.extendScalars f`, in Mathlib's; the comparison is
`extendScalarsIsoSheafification` at `f`, with the sheaves of rings spelled
`Stacks.SheafOfModules.Tensor.ringSheaf O₁` and `Stacks.SheafOfModules.Tensor.ringSheaf O₂`. -/
noncomputable def extendScalarsIsoFlatExtendScalars :
    extendScalars J f.hom (Stacks.SheafOfModules.Tensor.ringSheaf O₁).property
        (Stacks.SheafOfModules.Tensor.ringSheaf O₂).property ≅
      Stacks.FlatChangeOfRings.extendScalars f :=
  extendScalarsIsoSheafification f.hom J (Stacks.SheafOfModules.Tensor.ringSheaf O₁).property
    (Stacks.SheafOfModules.Tensor.ringSheaf O₂).property

variable (G : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf O₁))

/-- On local sections, `extendScalarsIsoFlatExtendScalars f` carries the image of a section under
the unit of the sealed sheafification to its image under Mathlib's sheafification unit
`Stacks.FlatChangeOfRings.toExtendScalarsVal f G`: `extendScalarsIsoSheafification_hom_app_unit`
at `f`. -/
theorem extendScalarsIsoFlatExtendScalars_hom_app_unit (X : Cᵒᵖ)
    (t : ((Stacks.FlatChangeOfRings.presheafExtendScalars f).obj G.val).obj X) :
    PresheafOfModules.Hom.app ((extendScalarsIsoFlatExtendScalars f).hom.app G).val X
        (PresheafOfModules.Hom.app ((commRingSheafificationAdjunction J O₂.obj
          (Stacks.SheafOfModules.Tensor.ringSheaf O₂).property).unit.app
            ((Stacks.PresheafOfModules.ChangeOfRings.changeOfRings f.hom).obj G.val)) X t) =
      PresheafOfModules.Hom.app (Stacks.FlatChangeOfRings.toExtendScalarsVal f G) X t :=
  extendScalarsIsoSheafification_hom_app_unit f.hom J _ _ G X t

/-- On local sections, the inverse of `extendScalarsIsoFlatExtendScalars f` carries the image of a
section under Mathlib's sheafification unit `Stacks.FlatChangeOfRings.toExtendScalarsVal f G` to
its image under the unit of the sealed sheafification:
`extendScalarsIsoSheafification_inv_app_unit` at `f`. -/
theorem extendScalarsIsoFlatExtendScalars_inv_app_unit (X : Cᵒᵖ)
    (t : ((Stacks.FlatChangeOfRings.presheafExtendScalars f).obj G.val).obj X) :
    PresheafOfModules.Hom.app ((extendScalarsIsoFlatExtendScalars f).inv.app G).val X
        (PresheafOfModules.Hom.app (Stacks.FlatChangeOfRings.toExtendScalarsVal f G) X t) =
      PresheafOfModules.Hom.app ((commRingSheafificationAdjunction J O₂.obj
        (Stacks.SheafOfModules.Tensor.ringSheaf O₂).property).unit.app
          ((Stacks.PresheafOfModules.ChangeOfRings.changeOfRings f.hom).obj G.val)) X t :=
  extendScalarsIsoSheafification_inv_app_unit f.hom J _ _ G X t

/-- **The transpose of the comparison along Stacks 03CZ is the unit of
`Stacks.FlatChangeOfRings.extendScalarsAdjunction`.** Both units are the presheaf-level unit
`x ↦ 1 ⊗ x` followed by a sheafification unit, and the comparison carries the sealed unit to
Mathlib's (`unit_comp_commRingSheafificationIso_inv_app`). -/
theorem homEquiv_extendScalarsIsoFlatExtendScalars_hom_app :
    (extendRestrictScalarsAdjunction J f.hom (Stacks.SheafOfModules.Tensor.ringSheaf O₁).property
        (Stacks.SheafOfModules.Tensor.ringSheaf O₂).property).homEquiv G _
        ((extendScalarsIsoFlatExtendScalars f).hom.app G) =
      (Stacks.FlatChangeOfRings.extendScalarsAdjunction f).unit.app G := by
  refine (SheafOfModules.fullyFaithfulForget _).map_injective ?_
  refine ((congrArg (SheafOfModules.forget _).map
    ((extendRestrictScalarsAdjunction J f.hom _ _).homEquiv_unit G _ _)).trans
      ((Functor.map_comp _ _ _).trans ?_)).trans
    (Stacks.FlatChangeOfRings.forget_map_extendScalarsAdjunction_unit_app f G).symm
  refine (congrArg (· ≫ _) (forget_map_extendRestrictScalarsAdjunction_unit_app J f.hom
    (Stacks.SheafOfModules.Tensor.ringSheaf O₁).property
    (Stacks.SheafOfModules.Tensor.ringSheaf O₂).property G)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)).trans
    (Adjunction.comp_unit_app
      (Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction f.hom)
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (Stacks.SheafOfModules.Tensor.ringSheaf O₂).obj)) G.val).symm
  exact ((Stacks.PresheafOfModules.ChangeOfRings.restrictScalars f.hom).map_comp _ _).symm.trans
    (congrArg (Stacks.PresheafOfModules.ChangeOfRings.restrictScalars f.hom).map
      (unit_comp_commRingSheafificationIso_inv_app J O₂.obj _ _))

end Stacks.Sheaves.RingedToposModules

end
