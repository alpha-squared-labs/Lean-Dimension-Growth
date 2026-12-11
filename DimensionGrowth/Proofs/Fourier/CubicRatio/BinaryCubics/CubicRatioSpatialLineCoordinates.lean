/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialCompactRanks
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularSquareCover
import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryLineCoordinates

/-! The original spatial graph before the quadratic base change.
The presentation is functorial in the number of spatial variables. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioChart
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 40000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] (U : K) (m : ℕ)
local notation "S" => RatioChart.Chart (denom U false)
local notation "D" => spatialRatioDenominator K m
local notation "A" => Localization.Away (D)
local notation "B" => Poly (S) m
local notation "j" => algebraMap (Poly K (m+1)) (A)
local notation "t" => chartT U false
local notation "w" => Fin.lastCases (motive := fun _ : Fin (m+1) ↦ (B)) (C (t)) (fun i : Fin m ↦ X i : Fin m → (B))

private theorem spatialLineDenom : IsUnit ((aeval (R:=K) (w)) (D)) := by
    simp only [spatialRatioDenominator,map_mul,map_sub,map_one,aeval_X,Fin.lastCases_last]
    have inv : IsUnit ((t)*(1-(t))) := (chartUnits U false).1.mul (chartUnits U false).2
    have v : IsUnit (C ((t)*(1-(t))) : B) := inv.map (C : (S) →+* (B))
    rw [map_mul,map_sub,map_one] at v
    exact v

private theorem spatialChartDenom : IsUnit (Polynomial.aeval ((j) (X (Fin.last m))) (denom U false)) := by
    rw [evalDenom]
    have h := IsLocalization.Away.algebraMap_isUnit («S»:=(A)) (D)
    change IsUnit ((j) (X (Fin.last m)) * (1-(j) (X (Fin.last m))))
    change IsUnit ((j) (X (Fin.last m) * (1-X (Fin.last m)))) at h
    rw [map_mul,map_sub,map_one] at h
    exact h

private def spatialLineEval : (A) →ₐ[K] (B) := by
  let f : Poly K (m+1) →ₐ[K] (B) := aeval (R:=K) (w)
  have good : IsUnit (f (D)) := spatialLineDenom U m
  exact IsLocalization.Away.liftAlgHom (D) (f:=f) good

private theorem spatialLineEval_mk (F : Poly K (m+1)) :
    spatialLineEval U m ((j) F) = aeval (w) F := by
  change IsLocalization.Away.lift (D) (spatialLineDenom U m) ((j) F) = _
  exact IsLocalization.Away.lift_eq (D) (spatialLineDenom U m) F

/-- Evaluation sends the original spatial variables to the polynomial
variables over the punctured ratio line, and the last variable to ρ. -/
theorem spatialRatio_lineCoordinates : ∃ e : (A) ≃ₐ[K] (B), ∀ F : Poly K (m+1),
    e ((j) F) = aeval (w) F := by
  let f := spatialLineEval U m
  have read := spatialLineEval_mk U m
  let t₀ := (j) (X (Fin.last m))
  have good := spatialChartDenom U m
  let β := fromParameter (denom U false) t₀ good
  have βt : β (t) = t₀ := fromParameter_parameter ..
  let g : (B) →ₐ[K] (A) := aevalTower β (fun i : Fin m ↦ (j) (X i.castSucc))
  have fx (i : Fin (m+1)) : f ((j) (X i)) = (w) i := (read (X i)).trans (aeval_X _ _)
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_,read⟩
  · apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · let C₀ := IsScalarTower.toAlgHom K (S) (B)
      have id : (f.comp g).comp C₀ = C₀ := by
        apply parameter_hom_ext
        change f (g (C (t))) = C (t)
        rw [show g (C (t)) = t₀ from (aevalTower_C ..).trans βt,fx]
        exact Fin.lastCases_last ..
      exact fun x ↦ DFunLike.congr_fun id x
    · intro i
      change f (g (X i)) = X i
      rw [show g (X i) = (j) (X i.castSucc) from aevalTower_X ..,fx]
      exact Fin.lastCases_castSucc ..
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (D))
    apply MvPolynomial.ringHom_ext
    · exact fun x ↦ (g.comp f).commutes x
    · intro i
      change g (f ((j) (X i))) = (j) (X i)
      rw [fx]
      cases i using Fin.lastCases with
      | last => rw [Fin.lastCases_last]; exact (aevalTower_C ..).trans βt
      | cast i => rw [Fin.lastCases_castSucc]; exact aevalTower_X ..

end DimensionGrowth.CubicRatio
