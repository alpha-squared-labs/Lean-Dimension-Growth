/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import Mathlib.Algebra.BigOperators.Fin

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFlagHeights
public import DimensionGrowth.Sharp.NormalShear
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ShortFlagHeights. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane


set_option maxHeartbeats 550000 in
theorem throughPlane (K : Type) [Field K] [NumberField K] (m d : ℕ) (hd : 2 ≤ d) :
    ∃ A ≥ (1:ℝ), ∀ (F : Poly K (m+4)), geoForm d F →
    ∀ (v : Fin (m+1) → Vec K (m+4)) (R : Fin (m+1) → ℝ),
      LinearIndependent K v → Monotone R → (∀ i, 1 ≤ R i ∧ v i ∈ integralBox K _ (R i)) →
      ∀ (x y : Vec K (m+4)), eval x F = 0 → gradientAt F x ≠ 0 → eval y F ≠ 0 →
      (∀ i, v i ⬝ᵥ x = 0) → (∀ i, v i ⬝ᵥ y = 0) →
      ∃ W : Submodule K (Vec K (m+4)), finrank K W = 4 ∧ x ∈ W ∧ ¬ SharpPencil.bad F d W ∧
        planeHeight W ≤ A*∏ i : Fin m, R i.succ := by
  let D := ((d+1)*d+1)*d
  obtain ⟨A,hA,space⟩ := dropFirst K m (m+4) D
  refine ⟨A,hA,?_⟩
  intro F geo v R ind order boxes x y on sm out hx hy
  let L := FractionRing (Poly K (m+4))
  let j := (algebraMap (Poly K (m+4)) L).comp C
  let φ := (algebraMap L (Alg L)).comp j
  obtain ⟨P,np,deg,test⟩ := axisTest geo hd x y on out sm
  obtain ⟨z,t,hit,tn,values⟩ := boundedNormals φ P np deg v ind
  obtain ⟨W,rk,hz,incl,small⟩ := space v R ind order boxes z t tn values
  refine ⟨W,by omega,incl x hx,?_,small⟩
  rintro ⟨q,J,eq,fail⟩
  apply fail
  apply SharpPencil.lift F geo.1 J ![z,x,y] _ (test z hit)
  intro i
  rw [eq]
  fin_cases i
  · exact hz
  · exact incl x hx
  · exact incl y hy

end DimensionGrowth.SharpPlane
