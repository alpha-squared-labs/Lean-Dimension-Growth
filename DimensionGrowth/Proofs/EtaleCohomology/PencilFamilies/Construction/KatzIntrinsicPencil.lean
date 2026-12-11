/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzLineBundleSection
public import StacksFrontier.AlgebraicGeometry.SectionProduct.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral

/-! Katz, Lemma 9. The terms L, H and G may be sections of twists,
with no ambient polynomial representative. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.Ample Stacks.GradedSections Stacks.SectionProduct Stacks.TensorPowers
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (A : X.Modules) (m : ℕ)
  (L : powSections A 1) (G : powSections A m)
  (H : Γ(natTensorPow A (1 + m), ⊤)) (t : Γ(X, ⊤))

/-- The global family of local sections defined by the pencil member. -/
def intrinsicPencilMember : (natTensorPow A (1 + m)).sections :=
  (Stacks.NonvanishingSpelling.sectionsEquiv X _).symm (H - t • globalSection X _ (mul L G))

@[simp] theorem intrinsicPencilMember_eval :
    (intrinsicPencilMember A m L G H t).eval (op ⊤) = H - t • globalSection X _ (mul L G) :=
  (Stacks.NonvanishingSpelling.sectionsEquiv X _).apply_symm_apply _

/-- The comparison dim Z(H,L) < dim(C ∩ Z(L)) on each geometric
component yields a regular pencil section H − tLG. The product is the
multiplication on the section ring of the given invertible sheaf. -/
theorem intrinsicPencil_member_regular {X : Scheme.{0}} [IsNoetherian X]
    (cm : AlgebraicGeometry.IsCohenMacaulay X) (O₁ : X.Modules) [IsInvertibleModule X O₁]
    (m : ℕ) (L : powSections O₁ 1) (G : powSections O₁ m)
    (H : Γ(natTensorPow O₁ (1 + m), ⊤))
    (dim : ∀ C ∈ irreducibleComponents X, let Z := (nonvanishingLocus _ (globalSection X _ L))ᶜ
      topologicalKrullDim (Z ∩ (nonvanishingLocus _ H)ᶜ : Set X) < topologicalKrullDim (C ∩ Z : Set X))
    (t : Γ(X, ⊤)) : AlgebraicGeometry.IsRegularSection X.sheaf.obj X.ringCatSheaf.property
      (intrinsicPencilMember O₁ m L G H t) := by
  let M := natTensorPow O₁ (1 + m)
  let : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    isInvertibleModule_natTensorPow O₁ (1 + m)
  apply pencil_section_regular_of_section_dimension cm M H _ _ _ dim t _ (intrinsicPencilMember_eval ..)
  rw [nonvanishingLocus_mul O₁ 1 m L G]
  exact Set.disjoint_left.mpr fun _ hz h ↦ hz h.1

/-- For Katz (H1), integral schemes require no Cohen–Macaulay hypothesis.
A point of Z(L) where H is nonzero rules out an identically zero pencil member. -/
theorem intrinsicPencil_member_regular_of_integral [IsIntegral X] [IsInvertibleModule X A]
    (dim : let Z := (nonvanishingLocus _ (globalSection X _ L))ᶜ
      topologicalKrullDim (Z ∩ (nonvanishingLocus _ H)ᶜ : Set X) < topologicalKrullDim Z) :
    AlgebraicGeometry.IsRegularSection X.sheaf.obj X.ringCatSheaf.property
      (intrinsicPencilMember A m L G H t) := by
  let M := natTensorPow A (1 + m)
  let : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    isInvertibleModule_natTensorPow A (1 + m)
  apply AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero M
  rw [intrinsicPencilMember_eval, sub_ne_zero]
  intro he
  apply dim.not_ge
  apply topologicalKrullDim_le_of_subset
  intro x hx
  refine ⟨hx, fun hH ↦ hx ?_⟩
  rw [he] at hH
  have hp := nonvanishingLocus_smul_subset M t _ hH
  rw [nonvanishingLocus_mul A 1 m L G] at hp
  exact hp.1

end DimensionGrowth.Katz
