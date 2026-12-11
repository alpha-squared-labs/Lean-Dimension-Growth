/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldBaseChangeFrobenius

/-! The underived coefficient twist used by CanonicalCompactSupportFrobenius. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.Frobenius
universe u r
namespace Stacks.EtaleCohomology

/-! ### The base change of a transformation `𝟭 ⟶ b_*` -/

section Twist

variable (Λ : Type r) [Ring Λ] {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) (a : Y' ⟶ Y') (b : Y ⟶ Y)
  (w : a ≫ g = g ≫ b)
  (ψ : 𝟭 (EtaleModules.{u, r} Λ Y) ⟶ etaleModuleDirectImage.{u, r} Λ b)

/-- The transformation `L ⟶ g_* a_* g^{-1} L` adjoint to the base change twist: `ψ`, then
`b_*` of the unit of `g^{-1} ⊣ g_*`, then the identification
`b_* g_* = (g ≫ b)_* = (a ≫ g)_* = g_* a_*`. -/
public def etaleModuleBaseChangeTwistAdj :
    𝟭 (EtaleModules.{u, r} Λ Y) ⟶
      (etaleModuleInverseImage.{u, r} Λ g ⋙ etaleModuleDirectImage.{u, r} Λ a) ⋙
        etaleModuleDirectImage.{u, r} Λ g :=
  ψ ≫ (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (etaleModuleInverseImageAdj.{u, r} Λ g).unit
      (etaleModuleDirectImage.{u, r} Λ b) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (etaleModuleInverseImage.{u, r} Λ g)
      ((etaleModuleDirectImageComp.{u, r} Λ g b (a ≫ g) w).hom ≫
        (etaleModuleDirectImageComp.{u, r} Λ a g (a ≫ g) rfl).inv) ≫
    (Functor.associator _ _ _).inv

/-- **The base change twist.**  For a commutative square `a ≫ g = g ≫ b` and a transformation
`ψ : 𝟭 ⟶ b_*`, the transformation `g^{-1} ⟶ a_* ∘ g^{-1}`: the adjoint, under
`g^{-1} ⊣ g_*`, of `Stacks.EtaleCohomology.etaleModuleBaseChangeTwistAdj`.  It is the base
change morphism `g^{-1} b_* ⟶ a_* g^{-1}` precomposed with `g^{-1} ψ`. -/
public def etaleModuleBaseChangeTwist :
    etaleModuleInverseImage.{u, r} Λ g ⟶
      etaleModuleInverseImage.{u, r} Λ g ⋙ etaleModuleDirectImage.{u, r} Λ a :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (etaleModuleBaseChangeTwistAdj.{u, r} Λ g a b w ψ)
      (etaleModuleInverseImage.{u, r} Λ g) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (etaleModuleInverseImage.{u, r} Λ g ⋙ etaleModuleDirectImage.{u, r} Λ a)
      (etaleModuleInverseImageAdj.{u, r} Λ g).counit ≫
    (Functor.rightUnitor _).hom

/-- The component of the base change twist at `L` is the adjoint of the component of
`Stacks.EtaleCohomology.etaleModuleBaseChangeTwistAdj`. -/
public lemma etaleModuleBaseChangeTwist_app (L : EtaleModules.{u, r} Λ Y) :
    (etaleModuleBaseChangeTwist.{u, r} Λ g a b w ψ).app L =
      ((etaleModuleInverseImageAdj.{u, r} Λ g).homEquiv _ _).symm
        ((etaleModuleBaseChangeTwistAdj.{u, r} Λ g a b w ψ).app L) := by
  simp [etaleModuleBaseChangeTwist, Adjunction.homEquiv_counit]

end Twist

section Frobenius

variable (Λ : Type r) [Ring Λ] {k : Type u} [Field k] [Fintype k] (Y : Over (Spec (.of k)))
  (kbar : Type u) [Field kbar] [Algebra k kbar] (p q : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p ^ q)

/-- **The canonical map `L|_{Y_k̄} ⟶ π̄_*(L|_{Y_k̄})`** for a sheaf `L` of `Λ`-modules on
`Y_étale`, where `π̄ = π_Y × id` is the base change of the geometric Frobenius: the base change
along `Y_k̄ ⟶ Y` of the Frobenius descent isomorphism `L ≅ (π_Y)_* L` of [Stacks, Tag 03SR]. -/
public def frobeniusBaseChangeTwist :
    etaleModuleInverseImage.{u, r} Λ (fieldBaseChangeProj Y kbar) ⟶
      etaleModuleInverseImage.{u, r} Λ (fieldBaseChangeProj Y kbar) ⋙
        etaleModuleDirectImage.{u, r} Λ (geometricFrobeniusBaseChange Y kbar p q hcard) :=
  etaleModuleBaseChangeTwist.{u, r} Λ (fieldBaseChangeProj Y kbar)
    (geometricFrobeniusBaseChange Y kbar p q hcard) (geometricFrobenius Y p q hcard).left
    (geometricFrobeniusBaseChange_comp_fst Y kbar p q hcard)
    (geometricFrobeniusPushforwardIso Y p q hcard (ModuleCat.{max (u + 1) r} Λ)).hom

end Frobenius
end Stacks.EtaleCohomology
