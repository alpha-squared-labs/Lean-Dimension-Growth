/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import StacksFrontier.Topology.Spectral.BijectionHomeomorph
import StacksFrontier.Topology.Dimension.DimensionLEOne
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The zero-dimensional generic fibre in ordinary direct-image finiteness. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

/-- For an immersion of finite-type schemes over an integral Noetherian
base, a zero-dimensional or empty generic source fibre makes the immersion
closed after shrinking the base. The ambient morphism need not be separated. -/
theorem exists_generic_closedImmersion_of_fiberDimension_le_zero {V Y S : Scheme.{0}}
    [IsIntegral S] [IsNoetherian S] (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b]
    (j : V ⟶ Y) [IsImmersion j] [QuasiCompact j]
    (dim : topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) ≤ 0) :
    ∃ W : S.Opens, (W : Set S).Nonempty ∧ IsClosedImmersion (j ∣_ (b ⁻¹ᵁ W)) := by
  have : IsLocallyNoetherian S := IsNoetherian.toIsLocallyNoetherian
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  let η := genericPoint S
  let f := j ≫ b
  let g : f.fiber η ⟶ b.fiber η := pullback.lift (f.fiberι η ≫ j) (f.fiberToSpecResidueField η)
    (by rw [Category.assoc]; exact f.fiber_fac η)
  have gf : g ≫ b.fiberι η = f.fiberι η ≫ j := pullback.lift_fst _ _ _
  have gt : g ≫ b.fiberToSpecResidueField η = f.fiberToSpecResidueField η := pullback.lift_snd _ _ _
  have : LocallyOfFiniteType (f.fiberToSpecResidueField η) := MorphismProperty.pullback_snd _ _
    (inferInstanceAs (LocallyOfFiniteType (j ≫ b)))
  have : LocallyOfFiniteType (g ≫ b.fiberToSpecResidueField η) := gt ▸ ‹LocallyOfFiniteType (f.fiberToSpecResidueField η)›
  have : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g (b.fiberToSpecResidueField η)
  let R := Set.range j.base
  have r : IsConstructible R := by simpa only [Set.image_univ] using j.isConstructible_image (s := Set.univ) .univ
  let Z := closure R \ R
  have cZ : IsConstructible Z := ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
    (isClosed_closure (s := R)).isOpen_compl).of_compl.sdiff r
  have misses : η ∉ b '' Z := by
    rintro ⟨y,⟨hcl,hy⟩,byη⟩
    obtain ⟨_,⟨x,rfl⟩,sp⟩ := r.exists_mem_specializes_of_mem_closure hcl
    have spb := sp.map b.continuous
    rw [byη] at spb
    have fx : f x = η := (spb.antisymm (genericPoint_specializes _)).eq
    let x' := (f.fiberHomeo η).symm ⟨x,fx⟩
    let y' := (b.fiberHomeo η).symm ⟨y,byη⟩
    have hx : b.fiberι η (g x') = j x := by
      change (g ≫ b.fiberι η) x' = j x
      rw [gf]; exact congrArg j (f.fiberι_fiberHomeo_symm _ _)
    have hy' : b.fiberι η y' = y := b.fiberι_fiberHomeo_symm _ _
    have sp' : g x' ⤳ y' := (b.fiberι η).isEmbedding.isInducing.specializes_iff.mp (by rwa [hx,hy'])
    have closed : IsClosed ({g x'} : Set (b.fiber η)) := g.closedPoints_subset_preimage_closedPoints
      (Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero dim x')
    have mem := sp'.mem_closure
    rw [closed.closure_eq] at mem
    exact hy ⟨x,hx.symm.trans ((congrArg (b.fiberι η) (Set.mem_singleton_iff.mp mem).symm).trans hy')⟩
  let W : S.Opens := ⟨(closure (b '' Z))ᶜ,isClosed_closure.isOpen_compl⟩
  have mem : η ∈ W := notMem_closure_of_mem_genericPoints_of_isConstructible
    (mem_genericPoints_of_isGenericPoint_univ (genericPoint_spec S)) (b.isConstructible_image cZ) misses
  let O := b ⁻¹ᵁ W
  refine ⟨W,⟨_,mem⟩,IsClosedImmersion.of_isPreimmersion (j ∣_ O) ?_⟩
  rw [range_snd_of_isPullback (isPullback_morphismRestrict j O).flip]
  have eq : O.ι ⁻¹' R = O.ι ⁻¹' closure R := by
    apply Set.Subset.antisymm (Set.preimage_mono subset_closure)
    intro y hc
    by_contra hr
    exact y.2 (subset_closure ⟨y.1,⟨hc,hr⟩,rfl⟩)
  exact eq ▸ isClosed_closure.preimage O.ι.continuous

/-- Every finite coefficient ring and every constructible sheaf satisfy the
ordinary direct-image induction in generic fibre dimension at most zero. -/
theorem genericOrdinaryImagesBelow_one (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ] :
    GenericOrdinaryImagesBelow k Λ 1 := by
  intro V Y S _ s _ _ b _ _ j _ _ F hc dim
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian S := ⟨⟩
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  have le {d : WithBot ℕ∞} (lt : d < (1:ℕ)) : d ≤ 0 := by
    cases d with
    | bot => exact bot_le
    | coe x =>
      have hx : x < (1:ℕ∞) := by exact_mod_cast lt
      exact_mod_cast (Order.le_of_lt_succ hx : x ≤ 0)
  obtain ⟨W,ne,ci⟩ := exists_generic_closedImmersion_of_fiberDimension_le_zero b j (le dim)
  let O := b ⁻¹ᵁ W
  have : TopologicalSpace.NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian O.toScheme := ⟨⟩
  refine ⟨W,ne,fun q ↦ (IsConstructibleEtaleModule Λ).prop_of_iso
    (openBaseChange_higherDirectImage Λ j O.ι (j ⁻¹ᵁ O).ι (j ∣_ O) (isPullback_morphismRestrict j O).flip F q).symm ?_⟩
  exact proper_higherDirectImage_constructible Λ (j ∣_ O) _
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ (j ⁻¹ᵁ O).ι F hc) q

end DimensionGrowth.Fourier
