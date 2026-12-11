/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldHilbert90
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtalePunctureCohomology
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

/-! The unique point of the spectrum of a field gives an acyclic
skyscraper containing any abelian sheaf. On a finite Galois cover,
one coordinate trivializes every one-cocycle of this skyscraper. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K]
local notation "S" => Spec (CommRingCat.of K)
local notation "Ab" => AddCommGrpCat.{0}
abbrev fieldPoint := Scheme.pointSmallEtale (geometricPoint (default : Spec (.of K)))
local notation "Φ" => fieldPoint K

theorem skyscraperUnit_mono (F : Sheaf (S).smallEtaleTopology Ab) :
    Mono ((Φ).skyscraperSheafAdjunction.unit.app F) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectMonomorphisms Ab).mono_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  obtain rfl : x = (default : S) := Subsingleton.elim _ _
  change Mono ((Φ).sheafFiber.map ((Φ).skyscraperSheafAdjunction.unit.app F))
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  have left : Function.LeftInverse
      ((Φ).skyscraperSheafAdjunction.counit.app ((Φ).sheafFiber.obj F))
      ((Φ).sheafFiber.map ((Φ).skyscraperSheafAdjunction.unit.app F)) := fun x ↦
    ConcreteCategory.congr_hom ((Φ).skyscraperSheafAdjunction.left_triangle_components F) x
  exact left.injective

variable (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
local notation "T" => galoisObject K L
local notation "D" => deck K L
variable (M : Ab)
local notation "F" => (Φ).skyscraperSheaf M

/-- In coordinates based at a geometric lift, the primitive of a
one-cocycle sends the translate by g to the base coordinate of c(g). -/
theorem skyscraper_cocycle_coboundary (c : (L ≃ₐ[K] L) → (F).obj.obj (op T))
    (hc : ∀ g h, c (g*h) = (F).obj.map (D g).op (c h) + c g) :
    ∃ b : (F).obj.obj (op T), ∀ g, c g = (F).obj.map (D g).op b - b := by
  let p := geometricPoint (default : S)
  obtain ⟨y,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective p
    (Subsingleton.elim _ default) T ⟨(default : Spec (.of L)),Subsingleton.elim (α := (S)) _ _⟩
  let e := Equiv.ofBijective _ (deck_enumerates K L default y)
  let v := Concrete.productEquiv (fun _ : (Φ).fiber.obj T ↦ M)
  let proj (i : (Φ).fiber.obj T) := Pi.π (fun _ : (Φ).fiber.obj T ↦ M) i
  have coord (g : L ≃ₐ[K] L) (z : (F).obj.obj (op T)) (i : (Φ).fiber.obj T) :
      proj i ((F).obj.map (D g).op z) = proj ((Φ).fiber.map (D g) i) z := by
    have eq := Pi.map'_comp_π (f := fun _ : (Φ).fiber.obj T ↦ M)
      (g := fun _ : (Φ).fiber.obj T ↦ M) ((Φ).fiber.map (D g)) (fun _ ↦ 𝟙 M) i
    rw [Category.comp_id] at eq
    exact ConcreteCategory.congr_hom eq z
  have translate (h g : L ≃ₐ[K] L) : (Φ).fiber.map (D g) (e h) = e (h*g) := by
    change (Φ).fiber.map (D g) ((Φ).fiber.map (D h) y) = (Φ).fiber.map (D (h*g)) y
    rw [deck_mul, Functor.map_comp_apply]
  let b := v.symm (fun i ↦ proj y (c (e.symm i)))
  have val (g : L ≃ₐ[K] L) : proj (e g) b = proj y (c g) := by
    simp only [proj, b, v, Concrete.productEquiv_symm_apply_π, Equiv.symm_apply_apply]
  refine ⟨b,fun g ↦ v.injective (funext fun i ↦ ?_)⟩
  obtain ⟨h,rfl⟩ := e.surjective i
  simp only [v,Concrete.productEquiv_apply_apply]
  change proj (e h) (c g) = (proj (e h)).hom (_ - _)
  rw [map_sub, coord, translate, val, val, hc, map_add]
  change proj (e h) (c g) = proj y ((F).obj.map (D h).op (c g)) + proj y (c h) - proj y (c h)
  rw [coord, add_sub_cancel_right]
  rfl

end DimensionGrowth.EtaleField
