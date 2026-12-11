module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensor

/-!
# The value of the base change comparison of a tensor product sheaf

`Stacks.Sheaves.RingedToposModules.extendScalarsTensorIso` is the comparison

`A₂ ⊗_{A₁} (F ⊗_{A₁} G) ≅ (A₂ ⊗_{A₁} F) ⊗_{A₂} (A₂ ⊗_{A₁} G)`

of base change along `θ : A₁ ⟶ A₂` with a tensor product of sheaves of modules. It is **step 6 of
the chain of six bijections of Tag 03EL**, `Stacks.SheafOfModules.pullbackTensorHomEquiv`. It is a
three-fold composite of isomorphisms of sheaves of modules, and its first factor is used
*inverted*, so nothing can be evaluated through it as it stands.

This file removes that inversion. The first factor is
`Stacks.Sheaves.RingedToposModules.extendScalarsSheafifyIso`, which is by construction the
sheafification of `Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsUnit`; composing the
comparison with *that morphism* instead of inverting it leaves an identity in which the inverse
does not appear, and whose right-hand side is a single sheafification of a morphism of
**presheaves** of modules. That presheaf-level morphism does have a formula on sections: its first
factor is `Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsTensorObjIso`, whose components are
`TensorProduct.AlgebraTensorModule.distribBaseChange` by `changeOfRingsTensorObjIso_hom_app`,
carrying `a ⊗ₜ (x ⊗ₜ y)` to `(a ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y)`, and its second is the tensor of two units of
the sealed sheafification `Stacks.SheafOfModules.Tensor.sheafification`, which extension of
scalars and the tensor product sheaf share.

## Main results

* `Stacks.Sheaves.RingedToposModules.extendScalarsTensorIso_hom_eq`: the comparison as its
  factors.
* `Stacks.Sheaves.RingedToposModules.changeOfRingsUnit_comp_extendScalarsTensorIso_hom`: **the
  value formula for step 6**, with the right-hand side one sheafification of an explicit morphism
  of presheaves of modules.

## Implementation notes

**Why `rw` is not used to cancel the inverse.** The target of the cancellation is literally
`e.hom ≫ e.inv ≫ h`, and `CategoryTheory.Iso.hom_inv_id_assoc` nevertheless does not apply by
`rw`: the two occurrences of `e` are produced by different elaborations and agree only at
*default* transparency, while `rw` unifies at `reducible`. The cancellation is therefore supplied
as a term — it is `extendScalarsSheafifyIso_hom_comp_extendScalarsTensorIso_hom_cancelInv` of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensor` — and so is the last step of
`changeOfRingsUnit_comp_extendScalarsTensorIso_hom`, which is the
discipline this directory prescribes for the seams of a composite, the same reason
`Stacks.Sheaves.DerivedPullback.pullbackTensorComparisonHom` exists at all.

**Why the first factor of `changeOfRingsUnit_comp_extendScalarsTensorIso_hom` is ascribed.** The
sheafification of `changeOfRingsUnit` lands in the sheafification of a change-of-rings presheaf,
which is the extension of scalars of a sheafification only after unfolding
`Stacks.Sheaves.RingedToposModules.extendScalars`. The ascription states that target, so that its
composite with the comparison elaborates without unfolding.

## What this file does not contain

**It does not prove a monoidal coherence, and it does not discharge
`Stacks.SheafOfModules.RingedToposPullback.PullbackCoherence`.** It supplies one of the inputs
that coherence was missing, namely the value formula for step 6 of the chain of Tag 03EL — the
one input shared by all three coherences. Two obligations recorded in
`StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.PullbackToposUnitorCoherence` and in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackMonoidal` remained when this was
written, and neither is touched here:

* for either unitality coherence, a formula on sections for the unit comparison
  `ν : f^*O_D ≅ O_C` (Mathlib's `SheafOfModules.pullbackObjUnitToUnit`, and this library's
  `Stacks.Sheaves.RingedToposModules.pullbackModulesObjUnitIso`), which came with none. **This
  one now exists**, at a common coefficient universe, as
  `moduleSheafFunctor_map_fSharpAdjunction_homEquiv_pullbackModulesObjUnitIso_inv` in the
  namespace `Stacks.Sheaves.RingedToposModules`, in
  `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackUnitValue`;
* for the associativity coherence, the transport of *triple* pairings across the adjunction
  `f⁻¹ ⊣ f_*`, the three-variable mirror of `Stacks.SheafOfModules.inverseImageBilinearEquiv`,
  which does not exist in any form.

Nothing here is specific to a differential graded module, to a morphism of ringed topoi, or to
Tag 0FSG: the statement is about base change of sheaves of modules along a morphism of presheaves
of commutative rings, which is where it belongs.

## References

* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace Stacks.Sheaves.RingedToposModules

open Stacks.PresheafOfModules.ChangeOfRings

section ExtendScalarsValue

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- **The comparison of a base change with a tensor product, as its factors**: the
sheafification comparison of `extendScalarsSheafifyIso` inverted, the sheafification of the
presheaf-level comparison of Tag 03CU, and the comparison
`Stacks.SheafOfModules.Tensor.sheafificationTensorUnitIso` of Tag 05NA. This is the definition,
restated so that a consumer need not unfold it. -/
theorem extendScalarsTensorIso_hom_eq (F G : SheafOfModules.{w} (commRingSheaf J A₁ h₁)) :
    (extendScalarsTensorIso θ h₁ h₂ F G).hom =
      (extendScalarsSheafifyIso θ h₁ h₂ (F.val ⊗ G.val)).inv ≫
        (Stacks.SheafOfModules.Tensor.sheafification
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
          (changeOfRingsTensorObjIso θ F.val G.val).hom ≫
        (Stacks.SheafOfModules.Tensor.sheafificationTensorUnitIso
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩
          ((changeOfRings θ).obj F.val) ((changeOfRings θ).obj G.val)).hom :=
  (Iso.eq_inv_comp (extendScalarsSheafifyIso θ h₁ h₂ (F.val ⊗ G.val))).2
    (extendScalarsSheafifyIso_hom_comp_extendScalarsTensorIso_hom_cancelInv θ h₁ h₂ F G)

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- **The value formula for step 6 of the chain of Tag 03EL.** The comparison

`A₂ ⊗_{A₁} (F ⊗_{A₁} G) ≅ (A₂ ⊗_{A₁} F) ⊗_{A₂} (A₂ ⊗_{A₁} G)`

composed with the sheafification of `changeOfRingsUnit` is the sheafification of a single
morphism of **presheaves** of modules: the presheaf-level base change comparison of Tag 03CU
followed by the tensor of the two units of the sealed sheafification with the forgetful functor
as right adjoint (`Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction`).

This is what step 6 was missing. Both factors of the presheaf-level morphism have a formula on
sections — the first is `TensorProduct.AlgebraTensorModule.distribBaseChange` in each component by
`Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsTensorObjIso_hom_app`, carrying
`a ⊗ₜ (x ⊗ₜ y)` to `(a ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y)`, and the second is a tensor of sheafification units — so
an identity of morphisms out of a base-changed tensor product can now be checked past step 6. The
left-hand side carries the comparison, the right-hand side does not. -/
theorem changeOfRingsUnit_comp_extendScalarsTensorIso_hom
    (F G : SheafOfModules.{w} (commRingSheaf J A₁ h₁)) :
    ((Stacks.SheafOfModules.Tensor.sheafification
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
          (changeOfRingsUnit θ h₁ (F.val ⊗ G.val)) : _ ⟶ (extendScalars J θ h₁ h₂).obj
            ((Stacks.SheafOfModules.Tensor.sheafification
              ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).obj
              (F.val ⊗ G.val))) ≫
        (extendScalarsTensorIso θ h₁ h₂ F G).hom =
      (Stacks.SheafOfModules.Tensor.sheafification
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
          ((changeOfRingsTensorObjIso θ F.val G.val).hom ≫
            PresheafOfModules.tensorHom (O := A₂)
              ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
                ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat)
                  h₂⟩).unit.app ((changeOfRings θ).obj F.val))
              ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
                ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat)
                  h₂⟩).unit.app ((changeOfRings θ).obj G.val))) :=
  (extendScalarsSheafifyIso_hom_comp_extendScalarsTensorIso_hom_cancelInv θ h₁ h₂ F G).trans
    ((Stacks.SheafOfModules.Tensor.sheafification
      ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map_comp
        _ _).symm

end ExtendScalarsValue

end Stacks.Sheaves.RingedToposModules

end
