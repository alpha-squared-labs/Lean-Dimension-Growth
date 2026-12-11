/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencilFlat
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzIntrinsicPencilSingular
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.FibreRegularity

/-! Katz, Estimates for “Singular” Exponential Sums, p. 885.
Regular points of a geometric member and smoothness of the total pencil. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.TensorPowers Stacks.GradedSections Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz

/-- The non-smooth points of a flat finitely presented family above a perfect
field-valued point are precisely the singular points of that field-valued fibre. -/
theorem fieldFibre_regular_iff_mem_smoothLocus {T S : Scheme.{0}} (π : T ⟶ S)
    [Flat π] [LocallyOfFinitePresentation π] {K : Type} [Field K] [PerfectField K]
    (t : Spec (.of K) ⟶ S) (x : ↥(pullback π t : Scheme.{0})) :
    x ∈ regularLocus (pullback π t) ↔ pullback.fst π t x ∈ π.smoothLocus := by
  let p := pullback.snd π t
  have : LocallyOfFinitePresentation p := inferInstanceAs (LocallyOfFinitePresentation (pullback.snd π t))
  have eq := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback (IsPullback.of_hasPullback π t)
    (Or.inl ‹Flat π›)
  change IsRegularLocalRing ((pullback π t).presheaf.stalk x) ↔ x ∈ (pullback.fst π t ⁻¹ᵁ π.smoothLocus)
  rw [← eq]
  have h := smoothAt_iff_isRegularLocalRing_stalk p x (by infer_instance)
  exact h.symm.trans ⟨fun a => Scheme.Hom.mem_smoothLocus.mpr (a.formallySmooth_stalkMap p x),
    fun a => InfinitesimalLifting.formallySmooth_stalkMap_smoothAt p x (Scheme.Hom.mem_smoothLocus.mp a)⟩

/-- On the original pencil, (H1) or (H1′) and (H2) give flatness over the
ground field. The resulting criterion applies to every algebraic-closure parameter. -/
theorem geometricPencilFibre_regular_iff_mem_smoothLocus {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) (hf : IsProjectiveMorphism f)
    (A : X.Modules) [IsInvertibleModule X A] (amp : IsAmple X A)
    (m : ℕ) (L : powSections A 1) (G : powSections A m) (H : Γ(natTensorPow A (1 + m), ⊤))
    (geom : IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) : Scheme) ∨
      (AlgebraicGeometry.IsCohenMacaulay X ∧
        ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X))
    (pos : 0 < topologicalKrullDim X)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set X) + 1 < topologicalKrullDim X) (z : AlgebraicClosure k) :
    let π := intrinsicTotalProjection f A m L G H
    letI : IsProper f := isProper_of_isProjectiveMorphism f hf
    letI : IsProper π := intrinsicTotalProjection_proper f A m L G H
    let t := pencilFieldParameter (k := k) z
    ∀ x : ↥(pullback π t : Scheme.{0}), x ∈ regularLocus (pullback π t) ↔ pullback.fst π t x ∈ π.smoothLocus := by
  intro π t x
  have : IsProper f := isProper_of_isProjectiveMorphism f hf
  have : IsProper π := intrinsicTotalProjection_proper f A m L G H
  have : Flat π := intrinsicTotalProjection_flat f hf A amp m L G H geom pos base
  exact fieldFibre_regular_iff_mem_smoothLocus π t x

end DimensionGrowth.Katz
