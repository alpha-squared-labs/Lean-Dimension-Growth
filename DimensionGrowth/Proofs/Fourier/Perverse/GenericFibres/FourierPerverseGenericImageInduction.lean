/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseCoordinateDetection
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseCoordinateDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyZeroComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! Generic dimension induction for ordinary constructibility on a proper model.
The induction tests the original restrictions to open base schemes. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "C" => IsConstructibleEtaleModule Λ

/-- Simultaneous ordinary constructibility of all degrees over a single
nonempty base open. -/
@[expose] def HasGenericOrdinaryImages {V Y S : Scheme.{0}} (b : Y ⟶ S) (j : V ⟶ Y) (F : A V) : Prop :=
  ∃ W : S.Opens, (W : Set S).Nonempty ∧ ∀ q : ℕ, (C) ((I (b ⁻¹ᵁ W).ι).obj (((D j).rightDerived q).obj F))

/-- Deligne's ordinary constructibility test for immersions in generic
dimension strictly below n, over integral finite-type bases over k. -/
@[expose] def GenericOrdinaryImagesBelow (n : ℕ) : Prop :=
  ∀ {V Y S : Scheme.{0}} [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b] (j : V ⟶ Y) [IsImmersion j] [QuasiCompact j]
    (F : A V), (C) F → topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) < n →
      HasGenericOrdinaryImages Λ b j F

/-- If the generic fibre is empty, each coefficient sheaf has zero higher
direct images on the same base open. This gives the initial induction step. -/
theorem genericOrdinaryImagesBelow_zero : GenericOrdinaryImagesBelow k Λ 0 := by
  intro V Y S _ s _ _ b _ _ j _ _ F _ dim
  let f := j ≫ b
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian S := ⟨⟩
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  have : LocallyOfFinitePresentation f := inferInstanceAs (LocallyOfFinitePresentation (j ≫ b))
  have : QuasiCompact f := inferInstanceAs (QuasiCompact (j ≫ b))
  have cr : IsConstructible (Set.range f.base) := by simpa only [Set.image_univ] using f.isConstructible_image (s := Set.univ) .univ
  have out : genericPoint S ∉ Set.range f.base := by
    rintro ⟨x,hx⟩
    have : Nonempty (f.fiber (genericPoint S)) := ⟨(f.fiberHomeo _).symm ⟨x,hx⟩⟩
    have : Nonempty (TopologicalSpace.IrreducibleCloseds (f.fiber (genericPoint S))) :=
      ⟨⟨closure {Classical.arbitrary _},isIrreducible_singleton.closure,isClosed_closure⟩⟩
    have nonneg : (0 : WithBot ℕ∞) ≤ topologicalKrullDim (f.fiber (genericPoint S)) := Order.krullDim_nonneg
    exact nonneg.not_gt (by exact_mod_cast dim)
  let W : S.Opens := ⟨(closure (Set.range f.base))ᶜ,isClosed_closure.isOpen_compl⟩
  have nw : genericPoint S ∈ W := notMem_closure_of_mem_genericPoints_of_isConstructible
    (mem_genericPoints_of_isGenericPoint_univ (genericPoint_spec S)) cr out
  let O := b ⁻¹ᵁ W
  have : IsEmpty (j ⁻¹ᵁ O).toScheme := ⟨fun x ↦ x.2 (subset_closure ⟨x.1,rfl⟩)⟩
  have : TopologicalSpace.NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian O.toScheme := ⟨⟩
  have : (IsConstructibleEtaleModule (X := O.toScheme) Λ).IsSerreClass := constructibleSerre Λ O.toScheme
  refine ⟨W,⟨_,nw⟩,fun q ↦ (C).prop_of_isZero ?_⟩
  exact (((D (j ∣_ O)).rightDerived q).map_isZero (isZero_etaleModules_of_isEmpty Λ _ _)).of_iso
    (openBaseChange_higherDirectImage Λ j O.ι (j ⁻¹ᵁ O).ι (j ∣_ O) (isPullback_morphismRestrict j O).flip F q)

private theorem dimension_preimage_le {V' V S : Scheme.{0}} (u : V' ⟶ V) [IsImmersion u]
    (f : V ⟶ S) (s : S) : topologicalKrullDim ((u ≫ f).fiber s) ≤ topologicalKrullDim (f.fiber s) := by
  rw [IsHomeomorph.topologicalKrullDim_eq _ ((u ≫ f).fiberHomeo s).isHomeomorph,
    IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo s).isHomeomorph]
  let a : (u ≫ f) ⁻¹' {s} → f ⁻¹' {s} := fun x ↦ ⟨u x.1,x.2⟩
  exact (u.isEmbedding.isInducing.comp IsInducing.subtypeVal).codRestrict
    (fun x ↦ (a x).property) |>.topologicalKrullDim_le

private theorem dim_lt_of_add_one_le {x y : WithBot ℕ∞} {n : ℕ} (le : x+1 ≤ y)
    (lt : y < (n+1:ℕ)) : x < n := by
  induction x using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe _
  | coe x =>
    induction y using WithBot.recBotCoe with
    | bot => exact absurd le (by simp)
    | coe y =>
      have le' : x+1 ≤ y := by exact_mod_cast le
      have lt' : y < (n+1:ℕ) := by exact_mod_cast lt
      have h : x+1 < (n:ℕ∞)+1 := by rw [← Nat.cast_one,← Nat.cast_add] at *; exact le'.trans_lt lt'
      exact_mod_cast ENat.add_lt_add_iff_right ENat.one_ne_top |>.mp h

private theorem constructible_on_image_open {X T : Scheme.{0}} (u : T ⟶ X) [IsOpenImmersion u]
    (M : A X) (hc : (C) ((I u).obj M)) : (C) ((I u.opensRange.ι).obj M) := by
  have h := isConstructibleEtaleModule_etaleModuleInverseImage Λ u.isoOpensRange.inv _ hc
  have c := (C).prop_of_iso ((etaleModuleInverseImageCompIso Λ u.isoOpensRange.inv u).app M).symm h
  simpa only [Scheme.Hom.isoOpensRange_inv_comp] using c

/-- Given the lower-dimensional induction hypothesis, constructibility of
the composite on a nonempty base open suffices for an immersion in a proper
model covered by affine coordinate charts. -/
theorem genericOrdinaryImages_proper_coordinateStep {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    {V Y S : Scheme.{0}} [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [IsProper b] (j : V ⟶ Y) [IsImmersion j] [QuasiCompact j]
    (F : A V) (hc : (C) F) (dim : topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) < (n+1:ℕ))
    {ι : Type} [Finite ι] (O : ι → Y.Opens) (cov : ⨆ a, O a = ⊤)
    (σ : ι → Type) [∀ a, Finite (σ a)] (e : ∀ a, (O a).toScheme ⟶ 𝔸(σ a; S))
    [∀ a, IsClosedImmersion (e a)] (fac : ∀ a, e a ≫ 𝔸(σ a; S) ↘ S = (O a).ι ≫ b)
    (B : S.Opens) (nb : (B : Set S).Nonempty)
    (base : ∀ q : ℕ, (C) ((I B.ι).obj (((D (j ≫ b)).rightDerived q).obj F))) :
    HasGenericOrdinaryImages Λ b j F := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian S := ⟨⟩
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  let π := 𝔸(PUnit; S) ↘ S
  let t (a : ι) (r : σ a) := e a ≫ AffineSpace.reindex (fun _ : PUnit ↦ r) S
  have fac' (a : ι) (r : σ a) : t a r ≫ π = (O a).ι ≫ b := by simp [t,π,fac]
  have charts (a : ι) (r : σ a) : HasGenericOrdinaryImages Λ (t a r) (j ∣_ O a)
      ((I (j ⁻¹ᵁ O a).ι).obj F) := by
    have : LocallyOfFiniteType (t a r ≫ π) := by rw [fac']; infer_instance
    have : LocallyOfFiniteType (t a r) := locallyOfFiniteType_of_comp _ π
    have : TopologicalSpace.NoetherianSpace (O a).toScheme := (O a).ι.isOpenEmbedding.isInducing.noetherianSpace
    have : QuasiCompact (t a r) := quasiCompact_of_noetherianSpace_source _
    let u := (j ⁻¹ᵁ O a).ι
    let i := j ∣_ O a
    have eq : i ≫ (O a).ι ≫ b = u ≫ j ≫ b := by rw [← Category.assoc,morphismRestrict_ι,Category.assoc]
    apply ih (π ≫ s) _ _ _ (isConstructibleEtaleModule_etaleModuleInverseImage Λ u F hc)
    apply dim_lt_of_add_one_le _ ((dimension_preimage_le u (j ≫ b) _).trans_lt dim)
    rw [← eq]
    exact topologicalKrullDim_fiber_genericPoint_add_one_le (i ≫ (O a).ι ≫ b) (i ≫ t a r)
      (by rw [Category.assoc,fac'])
  choose L nonempty good using charts
  have localGood (a : ι) (r : σ a) (q : ℕ) :
      (C) ((I ((O a).ι ''ᵁ (t a r ⁻¹ᵁ L a r)).ι).obj (((D j).rightDerived q).obj F)) := by
    let J := j ∣_ O a
    let U := t a r ⁻¹ᵁ L a r
    let M := ((D j).rightDerived q).obj F
    have pulled := (C).prop_of_iso ((I U.ι).mapIso
      (openBaseChange_higherDirectImage Λ j (O a).ι (j ⁻¹ᵁ O a).ι J (isPullback_morphismRestrict j (O a)).flip F q)).symm
      (good a r q)
    have c := (C).prop_of_iso ((etaleModuleInverseImageCompIso Λ U.ι (O a).ι).app M).symm pulled
    have eqO : (U.ι ≫ (O a).ι).opensRange = (O a).ι ''ᵁ U :=
      (Scheme.Hom.opensRange_comp U.ι (O a).ι).trans (congrArg _ U.opensRange_ι)
    have cg := constructible_on_image_open Λ (U.ι ≫ (O a).ι) M c
    rw [eqO] at cg
    exact cg
  obtain ⟨W,ne,_,hw⟩ := exists_constructible_higherDirectImages_of_coordinateOpens Λ j b F O cov σ e fac
    L nonempty localGood B nb base
  exact ⟨W,ne,hw⟩

end DimensionGrowth.Fourier
