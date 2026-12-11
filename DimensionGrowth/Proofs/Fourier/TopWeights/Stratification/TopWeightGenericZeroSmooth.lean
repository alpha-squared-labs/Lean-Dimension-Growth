/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericPureSmoothTests
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.CohenMacaulayRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! A bound of zero on the generic fibre of a smooth family forces every
source point to have relative dimension zero, also on a disconnected source. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 160000

/-- Every nonempty open neighbourhood on which the smooth fibre dimension
is constant meets the generic fibre. Hence a zero-dimensional generic fibre
forces the entire smooth morphism to be étale. -/
theorem etale_of_smooth_of_genericFiber_dimension_zero {X S : Scheme.{0}} [IrreducibleSpace S]
    (g : X ⟶ S) [Smooth g] (dim : topologicalKrullDim (g.fiber (genericPoint S)) ≤ 0) : Etale g := by
  have : UniversallyOpen g := UniversallyOpen.of_flat g
  apply (Etale.iff_smoothOfRelativeDimension_zero g).mpr
  apply Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq g 0
  intro x
  let d := relativeDimensionFunction g (isCohenMacaulay_fiber_of_smooth g)
  let n := d x
  let V : X.Opens := ⟨{y | d y = n},d.isLocallyConstant.isOpen_fiber n⟩
  have hx : x ∈ V := rfl
  have localDim (z : X) (hz : z ∈ V) : topologicalKrullDimAt (g.fiber (g z)) (g.asFiber z) = (n : WithBot ℕ∞) :=
    (relativeDimensionFunction_apply g _ z).trans (congrArg (fun a : ℕ ↦ (a : WithBot ℕ∞)) hz)
  have generic : genericPoint S ∈ g '' (V : Set X) := ((genericPoint_spec S).mem_open_set_iff
    (g.isOpenMap _ V.isOpen)).mpr (by simpa only [Set.univ_inter] using (show (g '' (V : Set X)).Nonempty from ⟨_,x,hx,rfl⟩))
  obtain ⟨y,hy,eq⟩ := generic
  have le : (n : WithBot ℕ∞) ≤ 0 := calc
    _ = _ := (localDim y hy).symm
    _ ≤ topologicalKrullDim (g.fiber (g y)) := topologicalKrullDimAt_le_topologicalKrullDim _
    _ = topologicalKrullDim (g.fiber (genericPoint S)) := congrArg (fun t ↦ topologicalKrullDim (g.fiber t)) eq
    _ ≤ 0 := dim
  have z : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast le)
  exact z ▸ localDim x hx

end DimensionGrowth
