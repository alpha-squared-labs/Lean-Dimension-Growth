/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparisonDef

/-! Pullback on Ext along an exact functor and a map of the first argument. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
namespace Stacks.Cohomology.ModuleComparison
open ModuleSheafCohomology
section ExtDelta

universe w uA uB

variable {A : Type uA} [Category.{w} A] [Abelian A] [HasExt.{w} A]
  {B : Type uB} [Category.{w} B] [Abelian B] [HasExt.{w} B]
  (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Pushing an `Ext` class along an exact functor and precomposing with a morphism**, as an
additive map `Ext Y Z n →+ Ext X (F.obj Z) n`.  Given `b : X ⟶ F.obj Y`, a class
`e : Ext Y Z n` is sent to `Ext.mk₀ b` composed with the image `e.mapExactFunctor F` of `e`
under `F`. -/
def extMapCompHom {X : A} {Y : B} (b : X ⟶ F.obj Y) (n : ℕ) (Z : B) :
    Ext.{w} Y Z n →+ Ext.{w} X (F.obj Z) n :=
  ((Ext.mk₀ b).precomp (F.obj Z) (zero_add n)).comp (F.mapExtAddHom Y Z n)

/-- `extMapCompHom` on a class, unfolded. -/
@[simp]
lemma extMapCompHom_apply {X : A} {Y : B} (b : X ⟶ F.obj Y) (n : ℕ) (Z : B)
    (e : Ext.{w} Y Z n) :
    extMapCompHom F b n Z e = (Ext.mk₀ b).comp (e.mapExactFunctor F) (zero_add n) := rfl

/-- **`extMapCompHom` as a natural transformation `Ext Y (-) n ⟶ Ext X (F -) n`.**  Both
functors act on morphisms by composing on the right with `Ext.mk₀`, and `Ext.mapExactFunctor`
turns that composition into the composition with the image morphism
(`Ext.mapExactFunctor_comp` and `Ext.mapExactFunctor_mk₀`), so naturality is associativity of
`Ext`-composition. -/
def extMapComp {X : A} {Y : B} (b : X ⟶ F.obj Y) (n : ℕ) :
    𝟭 B ⋙ extFunctorObj Y n ⟶ F ⋙ extFunctorObj X n where
  app Z := AddCommGrpCat.ofHom (extMapCompHom F b n Z)
  naturality Z Z' g := by
    have key : ∀ e : Ext.{w} Y Z n,
        (Ext.mk₀ b).comp ((e.comp (Ext.mk₀ g) (add_zero n)).mapExactFunctor F) (zero_add n) =
          ((Ext.mk₀ b).comp (e.mapExactFunctor F) (zero_add n)).comp
            (Ext.mk₀ (F.map g)) (add_zero n) := by
      intro e
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
      exact (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ b) (e.mapExactFunctor F)
        (Ext.mk₀ (F.map g)) (zero_add n)).symm
    ext e
    exact key e

end ExtDelta
end Stacks.Cohomology.ModuleComparison
