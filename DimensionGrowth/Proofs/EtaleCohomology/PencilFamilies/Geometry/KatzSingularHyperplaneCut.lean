/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzIntrinsicSingularLocus
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeProperties
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

/-! Katz, Lemma 12 (p. 885), for two scheme-theoretic principal cuts in an equidimensional ambient. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Stacks.Ample Stacks.NonvanishingOpen
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- The closed subscheme ideal defined by a section of an invertible sheaf. -/
abbrev intrinsicSectionIdeal {Y : Scheme.{0}} (A : Y.Modules) [h : IsInvertibleModule Y A] (s : Γ(A, ⊤)) :=
  @zeroScheme Y A h s

private theorem nonvanishing_iff_outside_section {Y : Scheme.{0}} (A : Y.Modules) [IsInvertibleModule Y A]
    (s : Γ(A, ⊤)) (x : Y) : x ∈ nonvanishingLocus A s ↔ x ∉ (intrinsicSectionIdeal A s).supportSet := by
  obtain ⟨V, hxV, ⟨t⟩⟩ := Stacks.SectionProduct.exists_trivialization_at A x
  obtain ⟨_, ⟨U,hU,rfl⟩, hxU, hUV⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  have hUV' : U ≤ V := hUV
  let a : Γ(Y, U) := Y.presheaf.map (homOfLE (show U ≤ V from hUV)).op (trivTop t s)
  have hcoord : (t.θ U (homOfLE hUV')) (A.presheaf.map (homOfLE le_top).op s) = a := by
    change triv t (homOfLE hUV') _ = _
    dsimp only [a, trivTop]
    rw [← triv_res t (𝟙 V) (homOfLE hUV') (homOfLE hUV') (A.presheaf.map (homOfLE le_top).op s)]
    rw [← Functor.map_comp_apply]
    rfl
  have : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property A := ‹IsInvertibleModule Y A›
  change _ ↔ _ ∉ (zeroScheme Y A s).supportSet
  rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := ⟨U,hU⟩) hxU,
    zeroScheme_ideal_of_trivialization Y A s ⟨U,hU⟩ (t.θ U (homOfLE hUV')) a hcoord,
    Scheme.zeroLocus_span, Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not]
  rw [show Y.basicOpen a = U ⊓ Y.basicOpen (trivTop t s) from Y.basicOpen_res ..]
  change _ ↔ _ ∧ _
  exact ⟨fun h => ⟨hxU, (Set.ext_iff.mp (nonvanishingLocus_inter t s) x).mp ⟨h, hxV⟩⟩,
    fun h => ((Set.ext_iff.mp (nonvanishingLocus_inter t s) x).mpr h.2).1⟩

variable {k : Type} [Field k] {X : Scheme.{0}} [IsNoetherian X] (f : X ⟶ Spec (.of k)) [IsProper f]
include f in
theorem singularLocus_dimension_of_nested_section (he : Equidimensional X) (I : X.IdealSheafData)
    (hp : Stacks.Divisors.IsLocallyPrincipal I) (A : I.subscheme.Modules)
    [IsInvertibleModule I.subscheme A] (amp : IsAmple I.subscheme A) (s : Γ(A, ⊤)) (closed : IsClosed (singularLocus I.subscheme))
    (dim : topologicalKrullDim (intrinsicSectionIdeal A s).subscheme + 2 ≤ topologicalKrullDim X) :
    topologicalKrullDim (singularLocus I.subscheme) ≤
      max 0 (topologicalKrullDim (singularLocus (intrinsicSectionIdeal A s).subscheme) + 1) := by
  classical
  have hA : AlgebraicGeometry.SheafOfModules.IsInvertible I.subscheme.sheaf.obj I.subscheme.ringCatSheaf.property A := ‹IsInvertibleModule I.subscheme A›
  let Z := intrinsicSectionIdeal A s
  let Y := I.subscheme
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
  have : IsNoetherian Y := {}
  let D := Scheme.IdealSheafData.vanishingIdeal (⟨singularLocus Y, closed⟩ : Closeds Y)
  have eq : (D.support : Set Y) = singularLocus Y := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have bound := closedLocus_dimension_le_ample_cut (I.subschemeι ≫ f) A amp s D
  rw [eq] at bound
  apply bound.trans
  apply max_le_max_left
  apply add_le_add_left
  have inc : singularLocus Y ∩ (nonvanishingLocus A s)ᶜ ⊆ Z.subschemeι '' singularLocus Z.subscheme := by
    rintro y ⟨hy, hn⟩
    have hs : y ∈ (Z.support : Set Y) := by
      by_contra h
      exact hn ((nonvanishing_iff_outside_section A s y).mpr h)
    rw [← Z.range_subschemeι] at hs
    obtain ⟨z,rfl⟩ := hs
    refine ⟨z, fun reg => hy ?_, rfl⟩
    exact regularAt_of_nested_principal_sections f I.subschemeι Z.subschemeι he dim z
      (principal_stalk_kernel I hp _) (principal_stalk_kernel Z (@isLocallyPrincipal_zeroScheme Y A hA s) z) reg
  exact (topologicalKrullDim_le_of_subset inc).trans
    (Z.subschemeι.isClosedEmbedding.isEmbedding.homeomorphImage (singularLocus Z.subscheme)).isHomeomorph.topologicalKrullDim_eq.ge
end DimensionGrowth.Katz
