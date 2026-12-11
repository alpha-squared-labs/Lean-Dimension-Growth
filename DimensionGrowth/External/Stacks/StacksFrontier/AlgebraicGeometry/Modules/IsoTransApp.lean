module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# A composite of isomorphisms of modules on a section

For isomorphisms `α : M ≅ N` and `β : N ≅ P` of `𝒪_Y`-modules and an isomorphism `e : M ≅ P`
with `e = α ≪≫ β`, the forward map of `e` on a section is the forward map of `β` applied to that
of `α`. It is stated in the two spellings of the action on sections:
`AlgebraicGeometry.Scheme.Modules.Hom.app`, and `PresheafOfModules.Hom.app` of the underlying
morphism `SheafOfModules.Hom.val`.

The equation `e = α ≪≫ β` is a hypothesis rather than a rewrite. Instantiate it at the
defining equation of an isomorphism defined as a composite (its `eq_1`), with both factors
given explicitly. The kernel then compares the unfolded definition with the factors argument
by argument, instead of evaluating the composite on the section.

## Main results

* `AlgebraicGeometry.Scheme.Modules.hom_app_apply_eq_of_eq_trans`
* `AlgebraicGeometry.Scheme.Modules.hom_val_app_apply_eq_of_eq_trans`
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The forward map of an isomorphism of modules that is a composite of two isomorphisms, on a
section over an open: the second factor applied to the first. -/
theorem hom_app_apply_eq_of_eq_trans {Y : Scheme.{u}} {M N P : Y.Modules} {e : M ≅ P}
    {α : M ≅ N} {β : N ≅ P} (h : e = α ≪≫ β) (U : Y.Opens) (x : Γ(M, U)) :
    e.hom.app U x = β.hom.app U (α.hom.app U x) := by
  subst h
  rfl

/-- `AlgebraicGeometry.Scheme.Modules.hom_app_apply_eq_of_eq_trans` in the spelling of the
underlying presheaves of modules: sections over `U : Y.Opensᵒᵖ`, and `PresheafOfModules.Hom.app`
of `SheafOfModules.Hom.val`. -/
theorem hom_val_app_apply_eq_of_eq_trans {Y : Scheme.{u}} {M N P : Y.Modules} {e : M ≅ P}
    {α : M ≅ N} {β : N ≅ P} (h : e = α ≪≫ β) (U : Y.Opensᵒᵖ) (x : M.val.obj U) :
    e.hom.val.app U x = β.hom.val.app U (α.hom.val.app U x) := by
  subst h
  rfl

end AlgebraicGeometry.Scheme.Modules
