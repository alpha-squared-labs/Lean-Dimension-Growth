/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelOpenSingle
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelResidueEndpoint
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates

/-! The two single endpoint estimates in the rational frames that define
the nonopposite table. The Segre frame may be nonsplit over the residue field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier

/-- A residue-field presentation and its geometric endpoint keep exactly
the same single Fourier summands in the original coordinates. -/
theorem nonzeroOutput_single_grid {k : Type} [Field k] [Fintype k] {n f t : ℕ}
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (H : NormalForms k t f) (M : NormalForms (Alg k) t f)
    (defined : ∀ i,M.outputs i=geometric (H.outputs i)) (E : Endpoint k n f t)
    (frame : endpointFrameOver E e) (mask : E.normalOpen={x | M.mapValue x≠0})
    (ψ : AddChar k ℂ) (nt : ψ≠1) (l : Vec k n) :
    E.original ψ 0 l false=singleFT ψ (centered E.F {x | H.mapValue (e x).2≠0}) l := by
  rw [singleEndpoint_original_eq_centeredFT E ψ nt l]
  have grid : {x : Vec k n | geomGrid E.openSet x}={x | H.mapValue (e x).2≠0} := by
    ext x
    let φ := algebraMap k (Alg k)
    change extendVec φ x∈E.openSet ↔ _
    rw [E.open_eq,frame x,mask]
    change M.mapValue (extendVec φ (e x).2)≠0 ↔ _
    have compat : M.mapValue (extendVec φ (e x).2)=extendVec φ (H.mapValue (e x).2) := by
      funext i
      rw [NormalForms.mapValue,defined]
      exact (MvPolynomial.map_eval ..).symm
    rw [compat]
    simp [extendVec,funext_iff,φ]
  rw [grid]

/-- Independent linear changes of input and output preserve the dimension
of every nonzero Segre fibre. The endpoint remains in its rational frame. -/
theorem segreFrame_singleEndpointIncidence {k : Type} [Field k] {n b : ℕ}
    (E : Endpoint k n 4 4) (M : NormalForms (Alg k) 4 4) (forms : E.H=M.outputs)
    (S V : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4)
    (tensor : ∀ x,V (M.mapValue x)=segreFourValues (S x)) (size : complexity E.openSet b)
    (mask : E.normalOpen={x | M.mapValue x≠0}) (l : Vec (Alg k) 4) :
    dimAtMost (singleEndpointIncidence E l) 2 := by
  have ind : LinearIndependent (Alg k) E.H := forms ▸ M.independent
  have read (x) : (endpointNormalForms E ind).mapValue x=M.mapValue x := by
    change (fun i ↦ eval x (E.H i))=_
    rw [forms]
    rfl
  apply singleEndpointIncidence_smallNonzeroFibres E ind _ _ size
  · intro y ny
    have eq : (endpointNormalForms E ind).fiber y=S.toLinearMap ⁻¹' {x | segreFourValues x=V y} := by
      ext x
      change (endpointNormalForms E ind).mapValue x=y ↔ segreFourValues (S x)=V y
      rw [read,←tensor,V.injective.eq_iff]
    rw [eq,affineDim_surjection_preimage _ S.surjective,S.ker]
    simpa using affineDim_le_of_dimAtMost (segreFour_nonzeroFibre_dimension (V y) (fun eq ↦ ny (V.map_eq_zero_iff.mp eq)))
  · intro x active
    rw [read]
    rw [mask] at active
    exact active

/-- Both bounds hold on the same nonzero-output open used by the pair
transform in each rational residue-field presentation. -/
theorem eightModel_frameSingle_of_open (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p<ringChar k →
      (∀ (E : Endpoint k 8 4 4) (M : NormalForms (Alg k) 4 4)
        (S V : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4), E.H=M.outputs →
        (∀ x,V (M.mapValue x)=segreFourValues (S x)) → E.normalOpen={x | M.mapValue x≠0} →
        complexity E.openSet b → algebraicSet E.openSetᶜ →
        ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ l,‖E.original ψ 0 l false‖≤C*residueSize k^5) ∧
      (∀ (E : Endpoint k 8 5 3) (M : NormalForms (Alg k) 3 5), E.H=M.outputs →
        E.normalOpen={x | M.mapValue x≠0} → complexity E.openSet b → algebraicSet E.openSetᶜ →
        ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ l,‖E.original ψ 0 l false‖≤C*residueSize k^5) := by
  obtain ⟨p,C,pos,estimate⟩ := orth b
  refine ⟨max p 2,C,pos,?_⟩
  intro k _ _ high
  have good := (le_max_left ..).trans_lt high
  have odd : ringChar k≠2 := by omega
  constructor
  · intro E M S V forms tensor mask size closed ψ nt l
    have dim := singleEndpoint_reduced_dimension E l 2 (segreFrame_singleEndpointIncidence E M forms S V tensor size mask _)
    have bd := estimate k good 8 4 4 E size.1 size closed ψ 0 l false 4 nt
      (fun _ j ↦ E.geometricRanks_reduced_above_dimension 0 l false ⟨b,size⟩ base odd ι ψ dim j)
    norm_num at bd
    exact bd
  · intro E M forms mask size closed ψ nt l
    have ind : LinearIndependent (Alg k) E.H := forms ▸ M.independent
    have active (x) (hx : x∈E.normalOpen) : (endpointNormalForms E ind).mapValue x≠0 := by
      change (fun i ↦ eval x (E.H i))≠0
      rw [forms]
      rw [mask] at hx
      exact hx
    have dim := singleEndpoint_reduced_dimension E l 1 (fiveTernary_singleEndpoint_dimension E (by decide) ind size active _)
    have bd := estimate k good 8 5 3 E size.1 size closed ψ 0 l false 2 nt
      (fun _ j ↦ E.geometricRanks_reduced_above_dimension 0 l false ⟨b,size⟩ base odd ι ψ dim j)
    norm_num at bd
    exact bd

end DimensionGrowth
