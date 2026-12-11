/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencilRegular
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalInduced
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIdealSequence
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeExactSequenceTwist

/-! The twisted short exact sequence in Katz, Lemma 9 (pp. 883–884). -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open Stacks.Ample Stacks.GradedSections Stacks.TensorPowers Stacks.SectionProduct
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Twists
/-- For each invertible twist M, multiplication by s and restriction to
its zero scheme give the short exact sequence used to compute χ of the fibre. -/
def pencilTwistsExact {X : Scheme.{0}} (D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D]
    (s : D.sections) : Prop := by
  letI : MonoidalCategory X.Modules :=
    Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
  exact ∀ (M : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M],
    let i := (AlgebraicGeometry.zeroScheme X D (s.eval (op ⊤))).subschemeι
    let u : M ⟶ M ⊗ D := (ρ_ M).inv ≫ M ◁ D.unitHomEquiv.symm s
    let v := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (M ⊗ D)
    ∃ h : u ≫ v = 0, (ShortComplex.mk u v h).ShortExact

theorem pencilTwistsExact_of_regular {X : Scheme.{0}} (D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D]
    (s : D.sections) (regular : AlgebraicGeometry.IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    pencilTwistsExact D s := fun M _ ↦ AlgebraicGeometry.shortExact_zeroScheme_twist_of_isRegularSection X D s regular M
/-- Multiplication by the section identifies its inverse line bundle with the ideal
of the zero scheme. The quotient map restricts functions to that zero scheme. -/
def pencilIdealExact {X : Scheme.{0}} (D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D]
    (s : D.sections) : Prop := by
  letI : MonoidalCategory X.Modules :=
    Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property
  let i := (AlgebraicGeometry.zeroScheme X D (s.eval (op ⊤))).subschemeι
  let N := AlgebraicGeometry.inverseTensorPower X D
  let u := ((ρ_ N).inv ≫ N ◁ D.unitHomEquiv.symm s) ≫
    (AlgebraicGeometry.inverseTensorPowerIsoUnit X D).hom
  let q := SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
  exact ∃ h : u ≫ q = 0, (ShortComplex.mk u q h).ShortExact

theorem pencilIdealExact_of_regular {X : Scheme.{0}} (D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D]
    (s : D.sections) (regular : AlgebraicGeometry.IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) :
    pencilIdealExact D s :=
  AlgebraicGeometry.shortExact_zeroScheme_ideal_of_isRegularSection X D s regular
end Twists

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

/-- Under (H1) or (H1′), the pencil base bound (H2) makes every member regular. -/
theorem intrinsicPencil_regular_of_codimension_two {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (ample : IsAmple X (natTensorPow A 1)) (m : ℕ) (L : powSections A 1) (G : powSections A m)
    (H : Γ(natTensorPow A (1 + m), ⊤)) (t : Γ(X, ⊤))
    (geom : IsIntegral X ∨ (AlgebraicGeometry.IsCohenMacaulay X ∧
      ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X) :
    AlgebraicGeometry.IsRegularSection X.sheaf.obj X.ringCatSheaf.property
      (intrinsicPencilMember A m L G H t) := by
  rcases geom with h | ⟨cm,equidim⟩
  · exact integral_pencilMember_regular_of_codimension_two f A ample m L G H t pos base
  · exact cm_pencilMember_regular_of_codimension_two f A ample m L G H t cm pos equidim base

/-- The ideal sequence on the geometric fibre in Katz, Lemma 9. -/
theorem intrinsicPencil_ideal_exact {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (ample : IsAmple X (natTensorPow A 1)) (m : ℕ) (L : powSections A 1) (G : powSections A m)
    (H : Γ(natTensorPow A (1 + m), ⊤)) (t : Γ(X, ⊤))
    (geom : IsIntegral X ∨ (AlgebraicGeometry.IsCohenMacaulay X ∧
      ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X) :
    @pencilIdealExact X _ (isInvertibleModule_natTensorPow A (1 + m))
      (intrinsicPencilMember A m L G H t) :=
  @pencilIdealExact_of_regular X _ (isInvertibleModule_natTensorPow A (1 + m)) _
    (intrinsicPencil_regular_of_codimension_two f A ample m L G H t geom pos base)

/-- The twisted fibre sequence for all pencil parameters in Katz, Lemma 9. -/
theorem intrinsicPencil_twists_exact {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (ample : IsAmple X (natTensorPow A 1)) (m : ℕ) (L : powSections A 1) (G : powSections A m)
    (H : Γ(natTensorPow A (1 + m), ⊤)) (t : Γ(X, ⊤))
    (geom : IsIntegral X ∨ (AlgebraicGeometry.IsCohenMacaulay X ∧
      ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X) :
    @pencilTwistsExact X _ (isInvertibleModule_natTensorPow A (1 + m))
      (intrinsicPencilMember A m L G H t) :=
  @pencilTwistsExact_of_regular X _ (isInvertibleModule_natTensorPow A (1 + m)) _
    (intrinsicPencil_regular_of_codimension_two f A ample m L G H t geom pos base)

end DimensionGrowth.Katz
