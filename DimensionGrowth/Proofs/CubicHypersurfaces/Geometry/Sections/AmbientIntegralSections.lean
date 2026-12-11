/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.IntegralThreeSpaceOpen
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientTwoScrolls
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound

/-! The Bertini input for a component containing the whole inner projection. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SpanningCubicProjection

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n s : ℕ}
variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

/-- A codimension-two component containing the inner image admits an
integral three-space section in every prescribed nonempty chart open. -/
theorem componentIntegral_inOpen (P : SpanningCubicProjection F S p) (e : Fin 4 ⊕ Fin s ≃ Fin n)
    (J : Ideal (Poly k n)) (minimal : J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes)
    (contains : P.imageClosure⊆zeroLocus k J) (A : Poly k (4*s)) (nz : A≠0) :
    ∃ W, eval W A≠0 ∧ (J.map (linearPullback (chartSectionMap e W)).toRingHom).radical.IsPrime := by
  have size : 4+s=n := by simpa using Fintype.card_congr e
  obtain ⟨projective,δ,_,degree⟩ := P.componentDegree (by omega) J minimal
  have spans : Submodule.span k (zeroLocus k J)=⊤ := by
    have full := (innerProjection_imageGeometry P.component.2.1 P.spans).2
    exact top_unique (full ▸ Submodule.span_mono ((zeroLocus_vanishingIdeal_le _).trans contains))
  have high := spanningProjective_degree_ge_codimension J projective degree spans (c:=2) (by omega)
  exact integralThreeSpace_inOpen J projective degree (by omega) (by omega) e A nz

end DimensionGrowth.SpanningCubicProjection
