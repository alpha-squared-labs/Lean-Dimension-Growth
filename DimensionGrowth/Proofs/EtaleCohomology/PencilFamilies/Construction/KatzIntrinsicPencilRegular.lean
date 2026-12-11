/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzAmpleSectionDimension
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencil
import StacksFrontier.AlgebraicGeometry.AmplePullbackCovering.Basic
import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme

/-! N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Lemma 9 (pp. 883–884). Under
either of Katz's geometric hypotheses, regularity follows from the codimension of the base
section. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.Ample Stacks.GradedSections Stacks.TensorPowers Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The hyperplane section of each positive-dimensional projective component
has dimension at least the dimension of the component minus one. -/
theorem component_dim_le_section_add_one {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (L : X.Modules) [IsInvertibleModule X L] (ample : IsAmple X L)
    (m : Γ(L, ⊤)) (C : Set X) (hC : C ∈ irreducibleComponents X)
    (pos : 0 < topologicalKrullDim C) :
    topologicalKrullDim C ≤ topologicalKrullDim (C ∩ (nonvanishingLocus L m)ᶜ : Set X) + 1 := by
  let η := hC.1.genericPoint
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({η} : Set X))
  let i := I.subschemeι
  have : IsIntegral I.subscheme := Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure η
  have : IsLocallyNoetherian I.subscheme := Scheme.IdealSheafData.isLocallyNoetherian_subscheme I
  have range : Set.range i = C :=
    I.range_subschemeι.trans ((Scheme.IdealSheafData.coe_support_vanishingIdeal _).trans
      (hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)).def)
  have emb := i.isClosedEmbedding.isEmbedding
  have hd : topologicalKrullDim I.subscheme = topologicalKrullDim C :=
    emb.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans (congrArg (fun Z : Set X ↦ topologicalKrullDim Z) range)
  let M := Stacks.AmpleLocallyClosed.pullbackModule i L
  let s := Stacks.NonvanishingPullback.pullbackGlobalSection i L m
  have amp : IsAmple I.subscheme M :=
    Stacks.AmplePullbackCovering.isAmple_modulePullback_of_immersion_or_isEmbedding i L ample
      (Or.inl ⟨inferInstance,inferInstance⟩)
  have nz := ample_section_has_zero (i ≫ f) (hd.trans_gt pos) M amp s
  have bound := section_dim_le_one_add (i ≫ f) M s nz
  rw [hd] at bound
  apply bound.trans
  apply add_le_add_left
  have he := (emb.homeomorphImage ((nonvanishingLocus M s)ᶜ : Set I.subscheme)).isHomeomorph.topologicalKrullDim_eq
  apply he.le.trans
  apply topologicalKrullDim_le_of_subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨range ▸ Set.mem_range_self x, fun h ↦ hx ((Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff i L m x).mpr h)⟩

variable {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A]
    (ample : IsAmple X (natTensorPow A 1)) (m : ℕ) (L : powSections A 1) (G : powSections A m)
    (H : Γ(natTensorPow A (1 + m), ⊤)) (t : Γ(X, ⊤))

include f ample in
/-- Under (H1), (H2) makes every intrinsic fibre equation a nonzerodivisor.
The dimension inequality uses the bottom value for the empty base in dimension one. -/
theorem integral_pencilMember_regular_of_codimension_two [IsIntegral X]
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X) :
    AlgebraicGeometry.IsRegularSection X.sheaf.obj X.ringCatSheaf.property
      (intrinsicPencilMember A m L G H t) := by
  apply intrinsicPencil_member_regular_of_integral A m L G H t
  have bound := section_dim_le_one_add f _ (globalSection X _ L)
    (ample_section_has_zero f pos _ ample _)
  exact lt_of_not_ge fun h ↦ (base.trans_le bound).not_ge (add_le_add_left h 1)

include f ample in
/-- Under (H1′), (H2) makes every intrinsic fibre equation a nonzerodivisor
even on a nonreduced scheme and without constraints on the vertex of any cone. -/
theorem cm_pencilMember_regular_of_codimension_two (cm : AlgebraicGeometry.IsCohenMacaulay X)
    (pos : 0 < topologicalKrullDim X)
    (equidim : ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X) :
    AlgebraicGeometry.IsRegularSection X.sheaf.obj X.ringCatSheaf.property
      (intrinsicPencilMember A m L G H t) := by
  apply intrinsicPencil_member_regular cm
  intro C hC
  have bound := component_dim_le_section_add_one f _ ample (globalSection X _ L) C hC
    ((equidim C hC).trans_gt pos)
  rw [equidim C hC] at bound
  exact lt_of_not_ge fun h ↦ (base.trans_le bound).not_ge (add_le_add_left h 1)

end DimensionGrowth.Katz
