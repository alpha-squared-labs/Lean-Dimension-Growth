/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.NestedCocycleTail.Basic
public import StacksFrontier.AlgebraicGeometry.ProjTwistCocycle.Pointwise
public import StacksFrontier.AlgebraicGeometry.ProjTwistCompTwistMap.Generic
public import StacksFrontier.AlgebraicGeometry.ThetaMultiplicative.Basic
public import StacksFrontier.AlgebraicGeometry.TwistRigidity.Pointwise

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

/-! ### Generic readings on sections -/

/-- **The restriction-to-pullback comparison on a restricted section** is the image of the section
under the unit of the pullback--pushforward adjunction. The inclusion of opens is a free
argument. -/
public theorem restrictIso_val_app_map {X Y : Scheme.{u}} (p : Y ⟶ X)
    [IsOpenImmersion p] (M : X.Modules) (T₀ : X.Opens)
    (i : p ''ᵁ (p ⁻¹ᵁ T₀) ⟶ T₀) (s : M.val.obj (op T₀)) :
    ((Scheme.Modules.restrictFunctorIsoPullback p).app M).hom.val.app (op (p ⁻¹ᵁ T₀))
        (M.val.map i.op s) = pullbackSectionOn p M T₀ s := by
  refine Eq.trans ?_ (pullbackSectionOn_eq_restrictIso p M T₀ s).symm
  refine congrArg (((Scheme.Modules.restrictFunctorIsoPullback p).app M).hom.val.app
    (op (p ⁻¹ᵁ T₀))) ?_
  exact (map_val_congr M i (homOfLE (p.image_preimage_le T₀)) s).trans
    (restrictAdjunction_unit_val_app p M T₀ s).symm

/-- **The adjoint transpose on a section**: the unit of the adjunction followed by the component of
the morphism at the preimage. -/
public theorem transpose_val_app {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules)
    {N : Y.Modules} (φ : (Scheme.Modules.pullback p).obj M ⟶ N) (T₀ : X.Opens)
    (s : M.val.obj (op T₀)) :
    (transpose p M φ).val.app (op T₀) s =
      φ.val.app (op (p ⁻¹ᵁ T₀)) (pullbackSectionOn p M T₀ s) := rfl

/-- **An isomorphism presented as the restriction-to-pullback comparison followed by a morphism out
of the pullback, read on a restricted section, is the adjoint transpose.** The subject `e` is an
explicit argument identified by an equation of *morphisms*: with the factorisation supplied
implicitly by `rfl` instead, the comparison is spelled as the composite in the conclusion and has
to be matched against its own name underneath a `val.app`, which is a `whnf` timeout. -/
public theorem restrict_val_app_eq_transpose {X Y : Scheme.{u}} (p : Y ⟶ X)
    [IsOpenImmersion p] {M : X.Modules} {N : Y.Modules}
    (φ : (Scheme.Modules.pullback p).obj M ⟶ N)
    (e : (Scheme.Modules.restrictFunctor p).obj M ⟶ N)
    (he : e = ((Scheme.Modules.restrictFunctorIsoPullback p).app M).hom ≫ φ)
    (T₀ : X.Opens) (i : p ''ᵁ (p ⁻¹ᵁ T₀) ⟶ T₀) (s : M.val.obj (op T₀)) :
    e.val.app (op (p ⁻¹ᵁ T₀)) (M.val.map i.op s)
      = (transpose p M φ).val.app (op T₀) s :=
  (comp_val_app_of _ φ he (p ⁻¹ᵁ T₀) (restrictIso_val_app_map p M T₀ i s)).trans
    (transpose_val_app p M φ T₀ s).symm

/-- **The leg of a chart comparison, read on a section.** One delta step on
`Stacks.AlgebraicGeometry.NestedCocycleTail.chartLeg`, at the level of variables. -/
public theorem chartLeg_apply {X Y : Scheme.{u}} (g : Y ⟶ X) [IsOpenImmersion g] {M : X.Modules}
    {N : Y.Modules} (e : (Scheme.Modules.restrictFunctor g).obj M ≅ N) {T : Y.Opens}
    {T₀ : X.Opens} (j : g ''ᵁ T ⟶ T₀) (t : M.val.obj (op T₀)) :
    chartLeg g e j t = e.hom.val.app (op T) (M.val.map j.op t) := rfl

/-- **A comparison which cancels against a comparison through a model is multiplicative when both
of those are.**

The nine comparisons are *local isomorphisms*, not functions coerced from them, and the three
products are functions on the sections the local isomorphisms are already indexed by. That is the
one structural decision this lemma carries: with the comparisons passed as coerced functions
instead, the nine carrier types have to be inferred from the lambdas, which at a concrete chart of
a relative projective spectrum exceeds the elaborator's recursion depth. Here they are read off
the local isomorphisms' own types, and nothing is inferred. -/
public theorem isMul_of_model {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {Mi Mj Mij Ni Nj Nij Qi Qj Qij : PresheafOfModules.{u} 𝒪} {W₀ V : Opens X} (hV : V ≤ W₀)
    (ei : TopCat.Sheaf.LocalModuleEquiv Mi Ni W₀)
    (ej : TopCat.Sheaf.LocalModuleEquiv Mj Nj W₀)
    (eij : TopCat.Sheaf.LocalModuleEquiv Mij Nij W₀)
    (bi : TopCat.Sheaf.LocalModuleEquiv Ni Qi W₀)
    (bj : TopCat.Sheaf.LocalModuleEquiv Nj Qj W₀)
    (bij : TopCat.Sheaf.LocalModuleEquiv Nij Qij W₀)
    (ai : TopCat.Sheaf.LocalModuleEquiv Mi Qi W₀)
    (aj : TopCat.Sheaf.LocalModuleEquiv Mj Qj W₀)
    (aij : TopCat.Sheaf.LocalModuleEquiv Mij Qij W₀)
    (pM : Mi.obj (op V) → Mj.obj (op V) → Mij.obj (op V))
    (pN : Ni.obj (op V) → Nj.obj (op V) → Nij.obj (op V))
    (pQ : Qi.obj (op V) → Qj.obj (op V) → Qij.obj (op V))
    (hi : IsComposite ei bi ai V hV hV) (hj : IsComposite ej bj aj V hV hV)
    (hij : IsComposite eij bij aij V hV hV)
    (hA : ∀ x y, aij.app V hV (pM x y) = pQ (ai.app V hV x) (aj.app V hV y))
    (hB : ∀ u v, bij.app V hV (pN u v) = pQ (bi.app V hV u) (bj.app V hV v))
    (x : Mi.obj (op V)) (y : Mj.obj (op V)) :
    eij.app V hV (pM x y) = pN (ei.app V hV x) (ej.app V hV y) :=
  (bij.app V hV).injective (((hij (pM x y)).trans (hA x y)).trans
    ((congrArg₂ pQ (hi x) (hj y)).symm.trans (hB (ei.app V hV x) (ej.app V hV y)).symm))

/-- **The same for a unit section.** -/
public theorem isOne_of_model {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {M N Q : PresheafOfModules.{u} 𝒪} {W₀ V : Opens X} (hV : V ≤ W₀)
    (e : TopCat.Sheaf.LocalModuleEquiv M N W₀) (b : TopCat.Sheaf.LocalModuleEquiv N Q W₀)
    (a : TopCat.Sheaf.LocalModuleEquiv M Q W₀) (uM : M.obj (op V)) (uN : N.obj (op V))
    (uQ : Q.obj (op V)) (hc : IsComposite e b a V hV hV) (hA : a.app V hV uM = uQ)
    (hB : b.app V hV uN = uQ) : e.app V hV uM = uN :=
  (b.app V hV).injective ((hc uM).trans (hA.trans hB.symm))

/-! ### The twisting sheaves, read at a point -/

section Pointwise

variable {R : Type u} {σ : Type w} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{u}} (g : AlgebraicGeometry.Proj 𝒜 ⟶ X)

/-- **Restriction in a twisting sheaf pushed forward along a morphism out of the projective
spectrum reindexes the family of values**, and does nothing else. -/
public theorem push_resLE_val (n : ℤ) {V V' : X.Opens} (hV : V' ≤ V)
    (x : (pushforwardVal g (twistingSheaf 𝒜 n)).obj (op V)) (y : ↥(g ⁻¹ᵁ V')) :
    ((pushforwardVal g (twistingSheaf 𝒜 n)).resLE hV x).val y = x.val ⟨y.val, hV y.property⟩ := rfl

/-- **The canonical product of two absolute twist sections commutes with restriction in the
pushforward.** Both sides have, at every point, the product of the two values. -/
public theorem push_resLE_product (i j : ℤ) {V V' : X.Opens} (hV : V' ≤ V)
    (a : (twistingSheaf 𝒜 i).val.obj (op (g ⁻¹ᵁ V)))
    (b : (twistingSheaf 𝒜 j).val.obj (op (g ⁻¹ᵁ V))) :
    (pushforwardVal g (twistingSheaf 𝒜 (i + j))).resLE hV
        (absoluteTwistProduct 𝒜 i j (g ⁻¹ᵁ V) a b)
      = absoluteTwistProduct 𝒜 i j (g ⁻¹ᵁ V')
          ((pushforwardVal g (twistingSheaf 𝒜 i)).resLE hV a)
          ((pushforwardVal g (twistingSheaf 𝒜 j)).resLE hV b) := by
  refine Subtype.ext (funext fun y => ?_)
  refine Eq.trans (push_resLE_val 𝒜 g (i + j) hV _ y) ?_
  refine Eq.trans (TwistRigidity.absoluteTwistProduct_apply 𝒜 i j (g ⁻¹ᵁ V) a b
    ⟨y.val, hV y.property⟩) ?_
  refine Eq.trans ?_ (TwistRigidity.absoluteTwistProduct_apply 𝒜 i j (g ⁻¹ᵁ V') _ _ y).symm
  exact congrArg₂ (· * ·) (push_resLE_val 𝒜 g i hV a y).symm (push_resLE_val 𝒜 g j hV b y).symm

/-- **The unit section commutes with restriction in the pushforward.** Both sides have the value
`1` at every point. -/
public theorem push_resLE_unit {V V' : X.Opens} (hV : V' ≤ V) :
    (pushforwardVal g (twistingSheaf 𝒜 0)).resLE hV (absoluteTwistUnit 𝒜 (g ⁻¹ᵁ V))
      = absoluteTwistUnit 𝒜 (g ⁻¹ᵁ V') := by
  refine Subtype.ext (funext fun y => ?_)
  refine Eq.trans (push_resLE_val 𝒜 g 0 hV _ y) ?_
  refine Eq.trans (ThetaMultiplicative.absoluteTwistUnit_apply 𝒜 (g ⁻¹ᵁ V)
      ⟨y.val, hV y.property⟩) ?_
  exact (ThetaMultiplicative.absoluteTwistUnit_apply 𝒜 (g ⁻¹ᵁ V') y).symm

end Pointwise

end Stacks.AlgebraicGeometry.TwistGluedProduct

end
