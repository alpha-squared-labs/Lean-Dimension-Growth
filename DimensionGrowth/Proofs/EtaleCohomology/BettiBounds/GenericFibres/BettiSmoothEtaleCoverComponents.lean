/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleIntegralCurveComponents
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen

/-! The components of a finite étale cover of a connected smooth affine
scheme are integral in every relative dimension. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections
def smoothAffineCoverComponents {k : Type} [Field k] {V U : Scheme.{0}} [IsAffine U] [PreconnectedSpace U]
    (d : ℕ) (p : V ⟶ U) [IsFinite p] [Etale p] (g : U ⟶ Spec (.of k)) [SmoothOfRelativeDimension d g] :
    IntegralEtaleComponentFamily p := by
  have := SmoothOfRelativeDimension.smooth d g
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (p ≫ g)
  have : IsAffine V := isAffine_of_isAffineHom p
  have : IsNoetherian V := {}
  have : Finite (ConnectedComponents V) := finiteCurveConnectedComponents_finite
  let W (i : ConnectedComponents V) : V.Opens :=
    ⟨ConnectedComponents.mk ⁻¹' {i}, (isOpen_discrete {i}).preimage ConnectedComponents.continuous_coe⟩
  have closed (i) : IsClosedImmersion (W i).ι :=
    (W i).isClosedImmersion_ι_iff.mpr ((isClosed_singleton : IsClosed {i}).preimage ConnectedComponents.continuous_coe)
  have conn (i) : ConnectedSpace (W i).toScheme := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
    apply isConnected_iff_connectedSpace.mp
    change _root_.IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  refine ⟨ConnectedComponents V, inferInstance, W, ?_, ?_, closed, ?_, fun _ ↦ inferInstance, fun _ ↦ inferInstance, ?_⟩
  · intro i j ne
    exact Opens.coe_disjoint.mp (Set.disjoint_left.mpr (fun x (hi : ConnectedComponents.mk x = i)
      (hj : ConnectedComponents.mk x = j) ↦ ne (hi.symm.trans hj)))
  · exact eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨ConnectedComponents.mk x,rfl⟩
  · intro i
    let h := (W i).ι ≫ p
    have : IsAffine (W i).toScheme := isAffine_of_isAffineHom h
    have : Smooth (h ≫ g) := inferInstance
    exact Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (h ≫ g)
  · intro i
    let h := (W i).ι ≫ p
    have cl : IsClopen (Set.range h) := ⟨h.isClosedMap.isClosed_range, h.isOpenMap.isOpen_range⟩
    exact Set.range_eq_univ.mp (cl.eq_univ (Set.range_nonempty h))

end DimensionGrowth.BettiPhaseGraph
