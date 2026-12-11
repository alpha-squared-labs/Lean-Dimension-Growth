/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalScalarChart

/-! The pullback of the endpoint open in the original scalar coordinates on the reduced support. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality FourierConstructibleCurve
set_option quotPrecheck false
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t) (h : Vec k n) (pair : Bool)
    (D : Chart (Alg k) (t+2)) (den : D.inequations = [])
    (eqs : chartEquations D = vanishingIdeal (Alg k) (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair))
local notation "frame" => E.originalScalarChartRing h pair D den eqs
local notation "origSet" => E.originalScalarDomain h pair
local notation "origMk" => Ideal.Quotient.mk (vanishingIdeal (Alg k) (origSet))

/-- Inverse image of a base coordinate polynomial in the original ring. -/
theorem originalScalarChartRing_symm_basePoly (p : Poly (Alg k) (t+2)) :
    (frame).symm (MvPolynomial.C (chartMap D p)) = (origMk) (E.scalarFramePolynomialEquiv.symm (MvPolynomial.C p)) := by
  apply (frame).injective
  rw [(frame).apply_symm_apply,E.originalScalarChartRing_mk,E.scalarFramePolynomialEquiv.apply_symm_apply,MvPolynomial.map_C]

/-- On the reduced closure, including points outside the original mask,
the pullback of the parameter open agrees with original membership. -/
theorem originalScalarChartOpen_point (O : (Spec (.of (chartRing D))).Opens)
    (mem : ∀ (a : Vec (Alg k) f) z, E.scalarLift a z ∈ (origSet) ↔ z ∈ chartOpenPoints D O)
    (x : zeroLocus (Alg k) (vanishingIdeal (Alg k) (origSet))) :
    Spec.map (CommRingCat.ofHom (frame).symm.toRingHom) (affinePoint (origSet) x) ∈
      freeChartProjection D f ⁻¹ᵁ O ↔ x.val ∈ (origSet) := by
  let y := E.scalarFrameEquiv.symm x.val
  let a : Vec (Alg k) f := front y
  let z : Vec (Alg k) (t+2) := back y
  have ex : E.scalarLift a z = x.val := (E.scalarFrameEquiv_append a z).symm.trans
    ((congrArg E.scalarFrameEquiv (show Fin.append a z = y from Fin.append_castAdd_natAdd)).trans (E.scalarFrameEquiv.apply_symm_apply x.val))
  let φ := ((evaluation (origSet) x).toRingHom.comp (frame).symm.toRingHom).comp (MvPolynomial.C (σ := Fin f))
  have pe : φ.comp (chartMap D) = eval z := by
    apply RingHom.ext
    intro p
    change evaluation (origSet) x ((frame).symm (MvPolynomial.C (chartMap D p))) = eval z p
    rw [E.originalScalarChartRing_symm_basePoly,evaluation_mk,←ex,
      ←E.scalarFramePolynomial_eval,E.scalarFramePolynomialEquiv.apply_symm_apply,eval₂_C]
  change chartKernelPoint φ ∈ O ↔ x.val ∈ (origSet)
  have pm : chartKernelPoint φ ∈ O ↔ z ∈ chartOpenPoints D O := by
    constructor
    · exact fun hz ↦ ⟨φ,pe,hz⟩
    · rintro ⟨ρ,hρ,hO⟩
      have e : ρ = φ := chartRing_hom_ext D (fun p ↦ DFunLike.congr_fun (hρ.trans pe.symm) p)
      exact e ▸ hO
  exact pm.trans ((mem a z).symm.trans (congrArg (fun v ↦ v ∈ (origSet)) ex).to_iff)

end DimensionGrowth.Endpoint
