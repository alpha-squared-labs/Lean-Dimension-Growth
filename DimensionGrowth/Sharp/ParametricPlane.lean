/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.Interpolate
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneBezout
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest


end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpParametricPlane : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n d D : ℕ}
    (G : Vec k n → Poly k 3) (b : Vec k n), 2 ≤ d →
    (∀ z, (G z).IsHomogeneous d) → Irreducible (G b) →
    (∀ y, Deg D (fun z ↦ eval y (G z))) →
    ∃ A : Poly k n, eval b A ≠ 0 ∧ A.totalDegree ≤ ((d+1)*d+1)*D ∧
      ∀ z, eval z A ≠ 0 → Irreducible (G z)

theorem Result.sharpParametricPlane : Claim.sharpParametricPlane := by
  intro k _ _ _ n d D G b degree hG good val
  obtain ⟨t,rfl⟩ : ∃ t, d=t+1 := ⟨d-1,by omega⟩
  have e (w : Vec k 2) : Deg D (fun z ↦ eval w (firstChart 1 (G z))) := by
    simp only [firstChart_eval]
    exact val _
  obtain ⟨U,space,co,spec⟩ := parametricPolynomial (fun z ↦ firstChart 1 (G z))
    (fun z ↦ (homogenized_firstChart (hG z)).1) e
  have deg := firstChart_degree_of_irreducible (hG b) good degree
  have ir := firstChart_irreducible (hG b) good (by omega) deg
  obtain ⟨A,hit,cap,keep⟩ := planeRuppert_familyCertificate U t D space co b
    (spec b ▸ ir) (spec b ▸ deg)
  refine ⟨A,hit,cap,fun z nz ↦ ?_⟩
  obtain ⟨irr,full⟩ := keep z nz
  rw [spec] at irr full
  have recover := (homogenized_firstChart (hG z)).2
  change (firstChart 1 (G z)).totalDegree = t+1 at full
  rw [←full] at recover
  exact recover ▸ homogenized_irreducible irr

end DimensionGrowth
