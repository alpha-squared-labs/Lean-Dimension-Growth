/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseFiniteFibres
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySingleDegreeEndpoint
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The complete set of four quadratic multiples has finite fibres on the
marked open. This bounds the original transform even for moving geometric
free directions. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]
local notation "Ω" => Alg k

/-- Over the scalar line all fibres of the actual masked incidence
are finite. The normal coordinates and the common factor may be geometric. -/
theorem planeBase_singleIncidence_dimension {n b : ℕ} (E : Endpoint k n 4 4)
    (y : Module.Dual Ω (Vec Ω 4)) (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4)
    (outputs : ∀ x, (fun i ↦ eval x (E.H i))=y x • e x)
    (openMask : ∀ x∈E.normalOpen, y x≠0) (size : complexity E.openSet b) (v : Vec Ω 4) :
    dimAtMost (singleEndpointIncidence E v) 1 := by
  obtain ⟨B,bounded⟩ := singleEndpointIncidence_complexity n 4 4 b
  apply incidence_dimension_over_tail (d:=1) (e:=0) _ ⟨B,bounded k E size v⟩ Set.univ
    (Or.inr ⟨1,affineDim_univ 1,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro a
  apply dimAtMost_zero_of_finite
  apply (planeBase_openFibre_finite y e (fun i ↦ -(v i)/(a 0))).subset
  intro x hx
  obtain ⟨nz,on,eq⟩ := hx
  have head : front (Fin.append x a)=x := funext (Fin.append_left x a)
  have last : Fin.append x a (Fin.last 4)=a 0 := Fin.append_right x a 0
  rw [head] at on
  rw [head,last] at eq
  rw [last] at nz
  refine ⟨openMask x on,funext fun i ↦ ?_⟩
  rw [←outputs]
  exact (eq_div_iff nz).mpr ((mul_comm ..).trans (eq i))

open Deligne EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Geometric endpoint orthogonality on the marked hyperplane complement of the count with a plane
in the base. -/
theorem planeBase_singleTransform (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (E : Endpoint k 8 4 4) (y : Module.Dual (Alg k) (Vec (Alg k) 4))
        (e : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4),
      (∀ x, (fun i ↦ eval x (E.H i))=y x • e x) →
      E.normalOpen={x | y x≠0} → complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ) (l : Vec k 8), ψ≠1 →
        ‖E.original ψ 0 l false‖ ≤ C*residueSize k^4 := by
  obtain ⟨p,C,positive,bound⟩ := orth (max 8 b)
  refine ⟨max 2 p,C,positive,?_⟩
  intro k _ _ good E y e outputs mask size ψ l nt
  have odd : ringChar k ≠ 2 := by omega
  have cx := size.enlarge (le_max_right 8 b)
  have dim := singleEndpoint_reduced_dimension E l 1
    (planeBase_singleIncidence_dimension E y e outputs (fun x hx ↦ by rwa [mask] at hx) size _)
  let N := (LinearMap.snd (Alg k) (Vec (Alg k) 4) (Vec (Alg k) 4)).comp E.frame.toLinearMap
  have closed : algebraicSet E.openSetᶜ := by
    have ker : E.openSetᶜ = ((y.comp N).ker : Set (Vec (Alg k) 8)) := by
      ext x
      change x ∉ E.openSet ↔ y (E.frame x).2=0
      rw [E.open_eq,mask]
      exact not_not
    rw [ker]
    exact subspace_zeroLocus _
  have ranks (i : ℕ) (hi : i>2) := E.geometricRanks_reduced_above_dimension 0 l false ⟨_,cx⟩ base odd ι ψ dim (by omega)
  have est := bound k ((le_max_right ..).trans_lt good) 8 4 4 E (le_max_left ..) cx closed ψ 0 l false 2 nt ranks
  norm_num [Real.rpow_natCast] at est
  exact est

end DimensionGrowth
