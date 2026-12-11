/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBasePointCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryImageLines
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame

/-! Coordinate invariance and the joint two-endpoint stratum for every
independent system of exactly five ternary quadrics. -/

public noncomputable section
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

private def endpointBlocks {a b : ℕ} (S : Vec k a ≃ₗ[k] Vec k a) (T : Vec k b ≃ₗ[k] Vec k b) :=
  ((splitEndpointCoordinates k a b).trans (S.prodCongr T)).trans (splitEndpointCoordinates k a b).symm

private theorem blocks_front {a b : ℕ} (S : Vec k a ≃ₗ[k] Vec k a) (T : Vec k b ≃ₗ[k] Vec k b)
    (z : Vec k (a+b)) : front (endpointBlocks S T z)=S (front z) :=
  funext (Fin.append_left _ _)

private theorem blocks_back {a b : ℕ} (S : Vec k a ≃ₗ[k] Vec k a) (T : Vec k b ≃ₗ[k] Vec k b)
    (z : Vec k (a+b)) : back (endpointBlocks S T z)=T (back z) :=
  funext (Fin.append_right _ _)

theorem fiveTernary_twoEndpoint_changeCoordinates (M Q : NormalForms k 3 5)
    (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (model : ∀ x,T (M.mapValue x)=Q.mapValue (S x)) (p : Vec k 3) (v : Vec k 5) :
    affineDim (twoEndpointFiber M p v)=affineDim (twoEndpointFiber Q (S p) (T v)) := by
  let E := endpointBlocks S (LinearEquiv.refl k (Vec k 2))
  have pull : twoEndpointFiber M p v=E.toLinearMap ⁻¹' twoEndpointFiber Q (S p) (T v) := by
    ext z
    simp only [twoEndpointFiber,Set.mem_setOf_eq,Set.mem_preimage,LinearEquiv.coe_toLinearMap,E,
      blocks_front,blocks_back,LinearEquiv.refl_apply,←map_add S,←model,←map_smul T,←map_add T,
      ←map_neg T,T.map_ne_zero_iff,T.injective.eq_iff]
  rw [pull,affineDim_surjection_preimage E.toLinearMap E.surjective,LinearEquiv.ker]
  simp

/-- The rank-one projection estimate with the original input and five
frequency coordinates and arbitrary original quadratic basis. -/
theorem fiveTernary_basePoint_codimension (M : NormalForms k 3 5) (base : M.base.Nonempty) :
    codimAtLeast {z : Vec k (3+5) | 2≤affineDim (twoEndpointFiber M (front z) (back z))} 3 := by
  obtain ⟨S,T,values⟩ := fiveTernary_basePoint_coordinates M base
  let Q := ternarySquareCentreNormalForms k
  let E := endpointBlocks S T
  have model (x) : T (M.mapValue x)=Q.mapValue (S x) := (values x).trans (ternarySquareCentreNormalForms_value _).symm
  have domain : {z : Vec k (3+5) | 2≤affineDim (twoEndpointFiber M (front z) (back z))} =
      E.toLinearMap ⁻¹' {z : Vec k (3+5) | 2≤affineDim (twoEndpointFiber Q (front z) (back z))} := by
    ext z
    change 2≤affineDim (twoEndpointFiber M (front z) (back z)) ↔ 2≤affineDim (twoEndpointFiber Q (front (E z)) (back (E z)))
    rw [fiveTernary_twoEndpoint_changeCoordinates M Q S T model,blocks_front,blocks_back]
  rw [domain]
  exact codimAtLeast_surjectivePreimage E.toLinearMap E.surjective (fiveTernary_squareCentre_codimension Q ternarySquareCentreNormalForms_value)

/-- The two-dimensional high fibre costs at least three conditions in
all eight displacement and output parameters. If the projective base is
empty it costs at least four. -/
theorem fiveTernary_twoEndpoint_codimension (M : NormalForms k 3 5) (two : (2:k)≠0) :
    codimAtLeast {z : Vec k (3+5) | 2≤affineDim (twoEndpointFiber M (front z) (back z))} 3 := by
  rcases M.base.eq_empty_or_nonempty with free|base
  · rcases fiveTernary_baseFree_codimension M two free with empty|⟨_,le⟩
    · exact Or.inl empty
    exact Or.inr ⟨by decide,le.trans (by decide : (4:WithBot ℕ∞)≤5)⟩
  exact fiveTernary_basePoint_codimension M base

end DimensionGrowth
