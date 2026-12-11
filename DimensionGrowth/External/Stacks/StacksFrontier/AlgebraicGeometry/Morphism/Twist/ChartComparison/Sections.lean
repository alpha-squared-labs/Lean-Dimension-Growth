/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.GluedTwistAlgebra.Assemble
public import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict
public import StacksFrontier.AlgebraicGeometry.Morphism.ChartPullback
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Comp
public import StacksFrontier.AlgebraicGeometry.TwistLocality.Basic
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Pullback
public import StacksFrontier.AlgebraicGeometry.Morphism.Twist.NestedCharts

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

/-! ### The chart comparison as a morphism on the relative Proj -/

section Theta

open Stacks.AlgebraicGeometry.ChartTransRelativeProj

variable (A)

/-- **The transpose of an identification of a restriction, on sections.** The unit of the
restriction--direct-image adjunction is a restriction map, and the direct image of a morphism acts
on the sections over an open as the morphism does over the inverse image. -/
public theorem restrictUnit_comp_map_app {X Y : Scheme.{u}} (a : X ⟶ Y) [IsOpenImmersion a]
    (M : Y.Modules) (K : X.Modules) (E : (Scheme.Modules.restrictFunctor a).obj M ≅ K)
    (V : Y.Opens) (s : M.val.obj (op V)) :
    ((Scheme.Modules.restrictAdjunction a).unit.app M ≫
          (Scheme.Modules.pushforward a).map E.hom).val.app (op V) s
      = E.hom.val.app (op (a ⁻¹ᵁ V))
          (M.val.map (homOfLE (a.image_preimage_le V)).op s) :=
  rfl

/-- The components of a composite of morphisms of sheaves of modules, on a section. -/
public theorem comp_val_app_apply {X : Scheme.{u}} {M N P : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ P)
    (V : X.Opens) (s : M.val.obj (op V)) :
    (φ ≫ ψ).val.app (op V) s = ψ.val.app (op V) (φ.val.app (op V) s) :=
  rfl

/-- The identification of the direct image of a direct image with the direct image along the
composite, followed by the congruence isomorphism, written out. -/
public theorem pushforwardCompCongr_eq {X P Q : Scheme.{u}} (a : P ⟶ Q) (c : Q ⟶ X)
    {cP : P ⟶ X} (hac : a ≫ c = cP) (K : P.Modules) :
    PushforwardCocycle.pushforwardCompCongr a c hac K =
      (Scheme.Modules.pushforwardComp a c).hom.app K ≫
        (Scheme.Modules.pushforwardCongr hac).hom.app K :=
  rfl

/-- **The identification collapses to the congruence isomorphism**: the pseudofunctoriality
factor of the direct image is the identity, both of its sides being the same object. -/
public theorem pushforwardCompCongr_eq_pushforwardCongr {X P Q : Scheme.{u}} (a : P ⟶ Q)
    (c : Q ⟶ X) {cP : P ⟶ X} (hac : a ≫ c = cP) (K : P.Modules) :
    PushforwardCocycle.pushforwardCompCongr a c hac K =
      (Scheme.Modules.pushforwardCongr hac).hom.app K := by
  refine Eq.trans (pushforwardCompCongr_eq a c hac K) ?_
  refine Eq.trans (CategoryTheory.eq_whisker
    (PushforwardCocycle.pushforwardComp_hom_app_eq_id a c K) _) ?_
  exact Category.id_comp _

/-- **The `n`-th relative twist is Tag 01NO's glued twist**, as an isomorphism: the identity, the
pieces of Tag 01NR's twist datum being the glued twists on the nose.

It is the identification at the level of sheaves, where the kernel compares the two spellings
argument by argument; on sections it compares them only by evaluating both glued twists. -/
public def relativeTwistIso (n : ℤ) :
    relativeTwist A n ≅ gluedTwist A n (ProjTwistCocycle.isNestedCocycle A n) :=
  Iso.refl _

end Theta

end Stacks.AlgebraicGeometry.Tag07ZGTwist

end
