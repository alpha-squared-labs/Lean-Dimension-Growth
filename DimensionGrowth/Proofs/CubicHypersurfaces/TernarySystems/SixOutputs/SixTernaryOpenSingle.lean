/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelOpenSingle
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint

/-! The single scalar on the same nonzero-output mask in the endpoint incidence estimates for
quadratic outputs. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier

theorem sixTernary_openSingle (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p<ringChar k →
      ∀ (E : Endpoint k 9 6 3) (M : NormalForms (Alg k) 3 6),
      E.H=M.outputs → E.normalOpen={x | M.mapValue x≠0} → complexity E.openSet b → algebraicSet E.openSetᶜ →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ l, ‖E.original ψ 0 l false‖≤C*residueSize k^6 := by
  obtain ⟨p,C,pos,estimate⟩ := orth b
  refine ⟨max p 2,C,pos,?_⟩
  intro k _ _ high E M forms mask size closed ψ nt l
  have odd : ringChar k≠2 := by omega
  have ind : LinearIndependent (Alg k) E.H := forms ▸ M.independent
  have active (x) (hx : x∈E.normalOpen) : (endpointNormalForms E ind).mapValue x≠0 := by
    change (fun i ↦ eval x (E.H i))≠0
    rw [forms]
    rw [mask] at hx
    exact hx
  have dim := singleEndpoint_reduced_dimension E l 1 (fiveTernary_singleEndpoint_dimension E (by decide) ind size active _)
  have bd := estimate k ((le_max_left ..).trans_lt high) 9 6 3 E size.1 size closed ψ 0 l false 2 nt
    (fun _ j ↦ E.geometricRanks_reduced_above_dimension 0 l false ⟨b,size⟩ base odd ι ψ dim j)
  norm_num at bd
  exact bd

end DimensionGrowth
