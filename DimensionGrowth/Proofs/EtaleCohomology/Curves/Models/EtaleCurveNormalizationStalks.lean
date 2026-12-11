/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveFiniteNormalization
public import TauCeti.Topology.KrullDimension.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Normal stalks of the relative compactification and the dimension bound
for a morphism with discrete geometric specialization fibres. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A specialization in a discrete fibre is trivial. Consequently a
locally quasi-finite morphism cannot increase the dimension of the source
above the dimension of the target. -/
theorem quasiFinite_dimension_le {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyQuasiFinite f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  let := specializationOrder X
  let := specializationOrder Y
  have inc : StrictMono f := by
    intro a b hab
    have sp : b ⤳ a := hab.le
    have image : f b ⤳ f a := sp.map f.continuous
    refine lt_of_le_of_ne image ?_
    intro eq
    have contra := (f.isDiscrete_preimage_singleton (f a)).eq_of_specializes sp eq.symm rfl
    exact hab.ne contra.symm
  rw [TauCeti.topologicalKrullDim_eq_iSup_coheight,TauCeti.topologicalKrullDim_eq_iSup_coheight,
    ← krullDim_eq_iSup_coheight, ← krullDim_eq_iSup_coheight]
  exact krullDim_le_of_strictMono f inc

/-- A dominant finite morphism preserves Krull dimension. The upper bound
uses discrete fibres, and the lower bound lifts specialization chains. -/
theorem finiteDominant_dimension_eq {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [IsDominant f] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  have closed := f.isClosedMap
  have surj := surjective_of_isDominant_of_isClosed_range f closed.isClosed_range
  exact (quasiFinite_dimension_le f).antisymm
    (closed.specializingMap.topologicalKrullDim_le_of_surjective surj.1)

/-- The normalization of any scheme in an integral normal affine cover
has normal local rings. On each affine chart, the integral closure inside
the upstairs coordinate ring is integrally closed inside that domain. -/
theorem relativeNormalization_normalStalks {V C : Scheme.{0}} [IsIntegral V]
    (f : V ⟶ C) [IsAffineHom f] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    (z : f.normalization) : IsIntegrallyClosed (f.normalization.presheaf.stalk z) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hz,_⟩ := C.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f.fromNormalization z)) isOpen_univ
  let W := f.fromNormalization ⁻¹ᵁ U
  have hW : IsAffineOpen W := hU.preimage f.fromNormalization
  have : Nonempty W := ⟨⟨z,hz⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := by
    have dense := f.toNormalization.denseRange
    obtain ⟨a,ha⟩ := dense.exists_mem_open W.isOpen (show (W : Set f.normalization).Nonempty from ⟨z,hz⟩)
    refine ⟨⟨a,?_⟩⟩
    change (f.toNormalization ≫ f.fromNormalization) a ∈ U at ha
    change f a ∈ U
    simpa only [Scheme.Hom.toNormalization_fromNormalization] using ha
  let R := Γ(C,U)
  let B := Γ(V,f ⁻¹ᵁ U)
  let := (f.app U).hom.toAlgebra
  have : IsIntegrallyClosed B := (hU.preimage f).isIntegrallyClosed_iff_forall_stalk.mpr
    (fun x _ ↦ normal x)
  have : IsIntegrallyClosed (integralClosure R B) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn (integralClosure R B) B
  have hw : IsIntegrallyClosed Γ(f.normalization,W) :=
    IsIntegrallyClosed.of_equiv (f.normalizationObjIso hU).symm.commRingCatIsoToRingEquiv
  exact hW.isIntegrallyClosed_iff_forall_stalk.mp hw z hz

end DimensionGrowth.EtaleCompactSections
