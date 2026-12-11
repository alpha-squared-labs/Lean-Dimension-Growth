/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierIntegralCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilIntegralTrace
public import Mathlib.CategoryTheory.CofilteredSystem

/-! Compatible coordinates on a tower of rank-one regular group-ring modules. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EndpointOrthogonality
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k]
local notation "Λ" => Integral k
local notation "L" a:arg => Level k a
local notation "M" => ModuleCat.{0} (Λ)

/-- A finite group ring, viewed as a module over the common integral ring. -/
abbrev regularLevelModule (a : ℕ) : M :=
  (ModuleCat.restrictScalars (modPow k a)).obj (ModuleCat.of (L a) (L a))

/-- Quotient of regular modules, linear over the integral group ring. -/
def regularReduction {m n : ℕ} (le : m ≤ n) : regularLevelModule k n ⟶ regularLevelModule k m := by
  letI : Module (Integral k) (L n) := Module.compHom _ (modPow k n)
  letI : Module (Integral k) (L m) := Module.compHom _ (modPow k m)
  exact ModuleCat.ofHom {
    toFun := reduce k le
    map_add' := map_add _
    map_smul' := fun r x ↦ by
      change reduce k le (modPow k n r * x) = modPow k m r * reduce k le x
      rw [map_mul, ← DFunLike.congr_fun (reduce_comp_modPow k le) r]
      rfl }

/-- The specified coefficient reductions as an integral module diagram. -/
def regularCoefficientDiagram : ℕᵒᵖ ⥤ M where
  obj a := regularLevelModule k a.unop
  map f := regularReduction k f.unop.le
  map_id a := by
    ext x
    obtain ⟨r,rfl⟩ := FixedSquareEllipticOpen.modPow_surjective (k := k) a.unop x
    exact DFunLike.congr_fun (reduce_comp_modPow k le_rfl) r
  map_comp f g := by
    ext x
    exact (DFunLike.congr_fun (compatible_levels k g.unop.le f.unop.le) x).symm

variable (T : ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k))
    (step : ∀ a : ℕ, Epi (T.map (homOfLE a.le_succ).op))
    (coord : ∀ a : ℕ, Nonempty (regularLevelModule k a ≅ T.obj (op a)))

omit [Fintype k] in
include step in
private theorem regularTower_surj {m n : ℕ} (le : m ≤ n) :
    Function.Surjective (T.map (homOfLE le).op) := by
  induction le with
  | refl =>
    rw [show (homOfLE (le_refl m)).op = 𝟙 (op m) from Subsingleton.elim _ _,T.map_id]
    exact Function.surjective_id
  | @step n le ih =>
    rw [show (homOfLE le.step).op = (homOfLE n.le_succ).op ≫ (homOfLE le).op from Subsingleton.elim _ _, T.map_comp]
    exact ih.comp ((ModuleCat.epi_iff_surjective _).mp (step n))

include step in
private def generatorDiagram : ℕᵒᵖ ⥤ Type where
  obj a := {x : T.obj a // Function.Surjective (fun r : Integral k ↦ r • x)}
  map f := ↾fun x ↦ ⟨T.map f x.val, fun y ↦ by
    obtain ⟨z,rfl⟩ := regularTower_surj k T step f.unop.le y
    obtain ⟨r,hr⟩ := x.property z
    exact ⟨r,((T.map f).hom.map_smul r x.val).symm.trans (congrArg (T.map f) hr)⟩⟩
  map_id a := by apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; exact ConcreteCategory.congr_hom (T.map_id a) x.val
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext; exact ConcreteCategory.congr_hom (T.map_comp f g) x.val

include step coord in
private theorem compatibleRegularGenerators :
    ∃ x : (a : ℕᵒᵖ) → T.obj a, (∀ a, Function.Surjective (fun r : Integral k ↦ r • x a)) ∧
      ∀ {a b} (f : a ⟶ b), T.map f (x a) = x b := by
  let D := generatorDiagram k T step
  let (a : ℕᵒᵖ) : Finite (T.obj a) := by
    have := finite_level k a.unop
    exact Finite.of_equiv (L a.unop) (coord a.unop).some.toLinearEquiv.toEquiv
  let (a : ℕᵒᵖ) : Finite (D.obj a) := inferInstanceAs (Finite (Subtype _))
  have (a : ℕᵒᵖ) : Nonempty (D.obj a) := by
    let e := (coord a.unop).some
    refine ⟨⟨e.hom (1 : L a.unop),fun y ↦ ?_⟩⟩
    obtain ⟨r,hr⟩ := FixedSquareEllipticOpen.modPow_surjective (k := k) a.unop (e.inv y)
    refine ⟨r, (e.hom.hom.map_smul r _).symm.trans ?_⟩
    change e.hom (modPow k a.unop r * 1) = y
    have mul : modPow k a.unop r * (1 : Level k a.unop) = (e.inv y : Level k a.unop) := (mul_one _).trans hr
    exact (congrArg (fun u : Level k a.unop ↦ e.hom u) mul).trans (e.toLinearEquiv.apply_symm_apply y)
  obtain ⟨x,hx⟩ := nonempty_sections_of_finite_inverse_system D
  exact ⟨fun a ↦ (x a).val,fun a ↦ (x a).property,fun f ↦ congrArg Subtype.val (hx f)⟩

private def regularCoordinate {a : ℕᵒᵖ} (e : regularLevelModule k a.unop ≅ T.obj a) (g : T.obj a) :
    regularLevelModule k a.unop ⟶ T.obj a :=
  (ModuleCat.restrictScalars (modPow k a.unop)).map (ModuleCat.ofHom
    (LinearMap.mulRight (L a.unop) (e.inv g : L a.unop))) ≫ e.hom

omit [Fintype k] in
private theorem regularCoordinate_apply {a : ℕᵒᵖ} (e : regularLevelModule k a.unop ≅ T.obj a) (g : T.obj a) (r : Λ) :
    regularCoordinate k T e g (modPow k a.unop r) = r • g :=
  (e.hom.hom.map_smul r (e.inv g)).trans (congrArg (r • ·) (e.toLinearEquiv.apply_symm_apply g))

include step coord in
/-- A single choice of compatible generators identifies the whole diagram
with the actual group-ring quotient system, including all transition maps. -/
@[no_expose] def regularTowerIso : regularCoefficientDiagram k ≅ T := by
  apply Nonempty.some
  obtain ⟨g,gen,nat⟩ := compatibleRegularGenerators k T step coord
  let e (a : ℕᵒᵖ) := (coord a.unop).some
  let u : regularCoefficientDiagram k ⟶ T := {
    app := fun a ↦ regularCoordinate k T (e a) (g a)
    naturality := fun {a b} f ↦ by
      ext x
      obtain ⟨r,rfl⟩ := FixedSquareEllipticOpen.modPow_surjective (k := k) a.unop x
      change regularCoordinate k T (e b) (g b) (reduce k f.unop.le (modPow k a.unop r)) =
        T.map f (regularCoordinate k T (e a) (g a) (modPow k a.unop r))
      rw [show reduce k f.unop.le (modPow k a.unop r) = modPow k b.unop r from
        DFunLike.congr_fun (reduce_comp_modPow k f.unop.le) r, regularCoordinate_apply,regularCoordinate_apply,
        (T.map f).hom.map_smul,nat f] }
  have (a : ℕᵒᵖ) : IsIso (u.app a) := by
    have : Finite ↑(regularLevelModule k a.unop) := finite_level k a.unop
    have sur : Function.Surjective (u.app a) := fun y ↦ by
      obtain ⟨r,hr⟩ := gen a y
      exact ⟨modPow k a.unop r,(regularCoordinate_apply k T (e a) (g a) r).trans hr⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(Finite.injective_iff_surjective_of_equiv (e a).toLinearEquiv.toEquiv).mpr sur,sur⟩
  have := NatIso.isIso_of_isIso_app u
  exact ⟨asIso u⟩

end DimensionGrowth.EndpointOrthogonality
