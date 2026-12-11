/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! Shrink a finite-type family away from a negative-dimensional generic fibre. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite-type family with negative generic fibre dimension has empty
source over an affine neighbourhood of the generic point of the base. -/
theorem exists_affineOpen_emptySource_of_genericDim_lt_zero {X S : Scheme.{0}} [IsIntegral S] [IsNoetherian S]
    (g : X ⟶ S) [LocallyOfFiniteType g] [QuasiCompact g] (bound : topologicalKrullDim (g.fiber (genericPoint S)) < 0) :
    ∃ W : S.Opens, IsAffineOpen W ∧ genericPoint S ∈ W ∧ IsEmpty (g ⁻¹ᵁ W).toScheme := by
  have : IsLocallyNoetherian S := @IsNoetherian.toIsLocallyNoetherian S inferInstance
  have cr : Topology.IsConstructible (Set.range g.base) := by simpa only [Set.image_univ] using g.isConstructible_image (s:=Set.univ) .univ
  have out : genericPoint S ∉ Set.range g.base := by
    rintro ⟨x,hx⟩
    have : Nonempty (g.fiber (genericPoint S)) := ⟨(g.fiberHomeo _).symm ⟨x,hx⟩⟩
    have : Nonempty (TopologicalSpace.IrreducibleCloseds (g.fiber (genericPoint S))) :=
      ⟨⟨closure {Classical.arbitrary _},isIrreducible_singleton.closure,isClosed_closure⟩⟩
    exact (Order.krullDim_nonneg (α:=TopologicalSpace.IrreducibleCloseds (g.fiber (genericPoint S)))).not_gt bound
  let V : S.Opens := ⟨(closure (Set.range g.base))ᶜ,isClosed_closure.isOpen_compl⟩
  have mem : genericPoint S ∈ V := Topology.notMem_closure_of_mem_genericPoints_of_isConstructible
    (mem_genericPoints_of_isGenericPoint_univ (genericPoint_spec S)) cr out
  obtain ⟨W,aff,hW,sub⟩ := exists_isAffineOpen_mem_and_subset mem
  exact ⟨W,aff,hW,⟨fun x ↦ sub x.property (subset_closure ⟨x.val,rfl⟩)⟩⟩

end DimensionGrowth
