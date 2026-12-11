/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence

/-! Compatible bases in a tower of finite cyclic modules. -/

@[expose] public noncomputable section
open CategoryTheory Opposite
namespace DimensionGrowth.BettiPhaseGraph
universe u v
variable {R : Type u} [CommRing R] (D T : ℕᵒᵖ ⥤ ModuleCat.{v} R)

/-- Suppose the reference tower has a compatible cyclic generator, and
the other tower has the same finite modules and surjective transitions.
Then the modules can be identified respecting every transition. -/
def finiteCyclicTowerIso (x : ∀ i, D.obj i)
    (gen : ∀ i, Function.Surjective (fun a : R ↦ a • x i))
    (compat : ∀ {i j} (f : i ⟶ j), D.map f (x i) = x j)
    [∀ i, Finite (D.obj i)] (level : ∀ i, Nonempty (D.obj i ≅ T.obj i))
    (onto : ∀ {i j} (f : i ⟶ j), Function.Surjective (T.map f)) : D ≅ T := by
  classical
  apply Nonempty.some
  let e (i) := (level i).some
  let G : ℕᵒᵖ ⥤ Type v := {
    obj i := {g : T.obj i // Function.Surjective (fun a : R ↦ a • g)}
    map := fun {i j} f ↦ ↾fun g ↦ ⟨T.map f g.val,fun y ↦ by
      obtain ⟨z,rfl⟩ := onto f y
      obtain ⟨a,rfl⟩ := g.property z
      exact ⟨a,((T.map f).hom.map_smul a g.val).symm⟩⟩
    map_id := fun i ↦ by ext g; exact ConcreteCategory.congr_hom (T.map_id i) g.val
    map_comp := fun f g ↦ by ext t; exact ConcreteCategory.congr_hom (T.map_comp f g) t.val }
  let (i : ℕᵒᵖ) : Finite (T.obj i) := Finite.of_equiv _ (e i).toLinearEquiv.toEquiv
  let (i : ℕᵒᵖ) : Finite (G.obj i) := inferInstanceAs (Finite {g : T.obj i // Function.Surjective (fun a : R ↦ a • g)})
  have (i : ℕᵒᵖ) : Nonempty (G.obj i) := by
    refine ⟨⟨(e i).hom (x i), fun y ↦ ?_⟩⟩
    obtain ⟨a,ha⟩ := gen i ((e i).inv y)
    exact ⟨a,((e i).hom.hom.map_smul a _).symm.trans
      ((congrArg (e i).hom ha).trans ((e i).toLinearEquiv.apply_symm_apply y))⟩
  obtain ⟨y,hy⟩ := nonempty_sections_of_finite_inverse_system G
  choose a ha using fun i ↦ gen i ((e i).inv (y i).val)
  let b (i) : D.obj i ⟶ T.obj i := a i • (e i).hom
  have base (i) : b i (x i) = (y i).val :=
    ((e i).hom.hom.map_smul (a i) _).symm.trans
      ((congrArg (e i).hom (ha i)).trans ((e i).toLinearEquiv.apply_symm_apply _))
  let t : D ⟶ T := {
    app := b
    naturality := fun {i j} f ↦ by
      ext z
      obtain ⟨c,rfl⟩ := gen i z
      change b j (D.map f (c • x i)) = T.map f (b i (c • x i))
      simp only [map_smul, compat, base]
      exact congrArg (c • ·) (congrArg Subtype.val (hy f)).symm }
  have (i : ℕᵒᵖ) : IsIso (t.app i) := by
    have sur : Function.Surjective (b i) := fun z ↦ by
      obtain ⟨c,hc⟩ := (y i).property z
      exact ⟨c • x i,((b i).hom.map_smul c _).trans ((congrArg (c • ·) (base i)).trans hc)⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(Finite.injective_iff_surjective_of_equiv (e i).toLinearEquiv.toEquiv).mpr sur,sur⟩
  have := NatIso.isIso_of_isIso_app t
  exact ⟨asIso t⟩

end DimensionGrowth.BettiPhaseGraph
