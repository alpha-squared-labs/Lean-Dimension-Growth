/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericCoordinateExcision
import Mathlib.Order.SuccPred.ENat

/-! Choose an affine smooth curve chart inside an actual dense smooth open
of an irreducible family and bound the generic fibre of its closed complement. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Topology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The entire source may be singular. An open smooth of relative dimension
one in the irreducible source yields an affine curve chart whose closed
complement has generic fibre of dimension at most zero. -/
theorem exists_affineCurve_with_zeroBoundary {X S : Scheme.{0}} [IrreducibleSpace X] [IsNoetherian X]
    [IsIntegral S] [IsAffine S] (g : X ⟶ S) (dim : topologicalKrullDim (g.fiber (genericPoint S)) ≤ 1)
    (O : X.Opens) (ne : (O : Set X).Nonempty) [SmoothOfRelativeDimension 1 (O.ι ≫ g)] :
    ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X).Nonempty ∧ U ≤ O ∧ IsAffineHom (U.ι ≫ g) ∧
      SmoothOfRelativeDimension 1 (U.ι ≫ g) ∧ ∃ (Z : Scheme.{0}) (z : Z ⟶ X), IsClosedImmersion z ∧
      Set.range U.ι.base = (Set.range z.base)ᶜ ∧ topologicalKrullDim ((z ≫ g).fiber (genericPoint S)) ≤ 0 := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨U,aff,mem,sub⟩ := exists_isAffineOpen_mem_and_subset hy
  have : IsAffine U.toScheme := aff
  have smooth : SmoothOfRelativeDimension 1 (U.ι ≫ g) := by
    rw [←X.homOfLE_ι sub,Category.assoc]
    exact SmoothOfRelativeDimension.etale_comp _ _ _
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨(U : Set X)ᶜ,U.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds X)
  let z := I.subschemeι
  have ran : Set.range z.base = (U : Set X)ᶜ := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have low := Fourier.fiberDimension_closedComplement_lt g _ U z ran 1 (by simpa only [Nat.cast_one] using dim)
    (Fourier.dense_sourceOpen_genericFiber g U (U.isOpen.dense ⟨y,mem⟩))
  exact ⟨U,aff,⟨y,mem⟩,sub,inferInstance,smooth,_,z,inferInstance,by rw [ran,compl_compl,U.range_ι],
    ENat.WithBot.lt_add_one_iff.mp (by simpa using low)⟩

end DimensionGrowth
