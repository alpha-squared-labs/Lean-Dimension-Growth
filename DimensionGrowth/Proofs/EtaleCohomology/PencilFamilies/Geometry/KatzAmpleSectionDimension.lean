/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzLineBundleSection
import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize
import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
import StacksFrontier.AlgebraicGeometry.RelativeAmple.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.KrullDimension.Field
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! The hyperplane intersection on the projective components in Katz, Lemma 9. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.Ample Stacks.NonvanishingSpelling Stacks.NonvanishingOpen
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- On a positive-dimensional proper integral scheme over a field, every
section of an ample line bundle has a zero. In particular the hyperplane
section on each reduced projective component of Katz's pencil is nonempty. -/
theorem ample_section_has_zero {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) [UniversallyClosed f] (dpos : 0 < topologicalKrullDim X)
    (L : X.Modules) [IsInvertibleModule X L] (ample : IsAmple X L) (m : Γ(L, ⊤)) :
    ∃ x : X, x ∉ nonvanishingLocus L m := by
  by_contra! h
  let s := (sectionsEquiv X L).symm m
  let φ := (toSheafOfModules X L).unitHomEquiv.symm s
  have : IsIso φ := by
    apply Stacks.SheafOfModules.isIso_of_isIso_val_app
    intro A
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (fun a => φ.val.app (op A.unop) a)
    simp_rw [show ∀ a, φ.val.app (op A.unop) a = _ from unitHom_app X L m A.unop]
    exact bijective_smul X L m (fun x _ ↦ h x)
  have : X.IsQuasiAffine := (Stacks.RelativeAmple.isQuasiAffine_iff_isAmple_of_iso_unitModule
    X L (asIso φ).symm).mpr ample
  have bound := X.toSpecΓ.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  change topologicalKrullDim X ≤ topologicalKrullDim (PrimeSpectrum Γ(X, ⊤)) at bound
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_zero_of_isField (isField_of_universallyClosed k f)] at bound
  exact dpos.not_ge bound

/-- On each integral component a nonempty section cuts the dimension by at most one.
The statement includes a section identically zero on that component. -/
theorem section_dim_le_one_add {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [IsLocallyNoetherian X]
    (L : X.Modules) [IsInvertibleModule X L] (m : Γ(L, ⊤))
    (nonempty : ∃ x : X, x ∉ nonvanishingLocus L m) :
    topologicalKrullDim X ≤ topologicalKrullDim ((nonvanishingLocus L m)ᶜ : Set X) + 1 := by
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨V, cov, triv⟩ := Stacks.SheafRankOne.exists_cover_trivialization_of_isInvertible
    (X := X.toRingedSpace) X.ringCatSheaf.property L
  obtain ⟨z, hz⟩ : ∃ z : X, x ∈ V z := Opens.mem_iSup.mp (cov ▸ Opens.mem_top x)
  obtain ⟨τ⟩ := triv z
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hz (V z).isOpen
  let a := X.presheaf.map (homOfLE (show U ≤ V z from hUV)).op (trivTop τ m)
  have cut (y : X) (hy : y ∈ U) : y ∈ X.basicOpen a ↔ y ∈ nonvanishingLocus L m := by
    rw [show X.basicOpen a = U ⊓ X.basicOpen (trivTop τ m) from X.basicOpen_res ..]
    change (_ ∧ _) ↔ _
    have eq := Set.ext_iff.mp (nonvanishingLocus_inter τ m) y
    exact ⟨fun h ↦ (eq.mpr h.2).1, fun h ↦ ⟨hy, eq.mp ⟨h,hUV hy⟩⟩⟩
  have hne : ¬ IsUnit a := fun hu ↦ hx ((cut x hxU).mp
    ((X.mem_basicOpen a x hxU).mpr (hu.map (X.presheaf.germ U x hxU).hom)))
  obtain ⟨⟨P,hP⟩⟩ := (Ideal.span {a}).nonempty_minimalPrimes (by simpa using hne)
  let q : PrimeSpectrum Γ(X, U) := ⟨P,hP.isPrime⟩
  let y := hU.fromSpec q
  have hy : y ∈ U := hU.range_fromSpec.le ⟨q,rfl⟩
  have hq : hU.primeIdealOf ⟨y,hy⟩ = q :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨y,hy⟩)
  have hyZ : y ∉ nonvanishingLocus L m := by
    intro h
    have hd : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a := (cut y hy).mpr h
    rw [hU.fromSpec_preimage_basicOpen] at hd
    exact hd (hP.le (Ideal.subset_span (Set.mem_singleton a)))
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have height : ringKrullDim (X.presheaf.stalk y) ≤ 1 := by
    rw [hU.ringKrullDim_stalk_eq_height y hy, hq]
    exact_mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  let : Algebra k (X.residueField y) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation y).hom.toAlgebra
  have dimension : topologicalKrullDim X =
      topologicalKrullDim (closure ({y} : Set X)) + ringKrullDim (X.presheaf.stalk y) := by
    rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f y,
      topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f y,
      topologicalKrullDim_closure_singleton_eq_trdeg k X f y]
  rw [dimension]
  exact add_le_add (topologicalKrullDim_le_of_subset (closure_minimal
    (Set.singleton_subset_iff.mpr hyZ) (isOpen_nonvanishingLocus X L m).isClosed_compl)) height

end DimensionGrowth.Katz
