/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryOriginalCompactRank
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveAffineModels

/-! The affine plane over the punctured ratio line of a binary cubic and the original
three-variable binary open have the same coordinate ring. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioChart RatioLeray
set_option autoImplicit false
set_option quotPrecheck false
variable {K : Type} [Field K] (U : K) (hu : U ≠ 0)
local notation "S" => ratioTorusSource U false
local notation "B" => Poly (S) 2
local notation "D" => (X (2 : Fin 3) * (1-X 2) : Poly K 3)
local notation "R" => Localization.Away (D)
local notation "j" => algebraMap (Poly K 3) (R)
local notation "z" => (![X 0,X 1,C (rho U false)] : Fin 3 → B)

theorem lineEquiv_rho : lineEquiv U hu (rho U false) = parameter (denom U false) := by
  simp only [lineEquiv,AlgEquiv.ofAlgHom_apply,fromCoordinates_rho]

include hu in
theorem lineSpatialDenominator : IsUnit ((aeval (z)) (D)) := by
  rw [map_mul,map_sub,map_one,aeval_X]
  change IsUnit (C (rho U false) * (1-C (rho U false)) : B)
  have u := (rhoFactors U hu false).1.mul (rhoFactors U hu false).2
  simpa only [map_mul,map_sub,map_one] using u.map (C : (S) →+* (B))

def binaryLineToChart : (R) →ₐ[K] (B) := IsLocalization.Away.liftAlgHom (D) (lineSpatialDenominator U hu)

theorem binaryLineToChart_mk (F : Poly K 3) :
    binaryLineToChart U hu ((j) F) = aeval (z) F := IsLocalization.Away.lift_eq (D) (lineSpatialDenominator U hu) F

def lineToSpatial : (S) →ₐ[K] (R) := by
  let a := (j) (X 2)
  have un : IsUnit (Polynomial.aeval a (denom U false)) := by
    rw [evalDenom]
    change IsUnit ((j) (X 2) * (1-(j) (X 2)))
    have h : IsUnit ((j) (D)) := IsLocalization.Away.algebraMap_isUnit (D)
    simpa only [map_mul,map_sub,map_one] using h
  exact (fromParameter (denom U false) a un).comp (lineEquiv U hu).toAlgHom

theorem lineToSpatial_rho : lineToSpatial U hu (rho U false) = (j) (X 2) := by
  simp only [lineToSpatial,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,lineEquiv_rho,fromParameter_parameter]

include hu in
theorem binaryLineHom_ext {A : Type} [CommRing A] [Algebra K A] (f g : (S) →ₐ[K] A)
    (h : f (rho U false)=g (rho U false)) : f=g := by
  let e := lineEquiv U hu
  have eq : f.comp e.symm.toAlgHom = g.comp e.symm.toAlgHom := by
    apply parameter_hom_ext
    change f (e.symm (parameter _)) = g (e.symm (parameter _))
    rw [←lineEquiv_rho U hu]
    simpa only [e,AlgEquiv.symm_apply_apply] using h
  apply AlgHom.ext
  intro a
  simpa only [AlgEquiv.symm_apply_apply] using (show f (e.symm (e a)) = g (e.symm (e a)) from DFunLike.congr_fun eq (e a))

/-- This identifies the original spatial open with the affine plane over
`λρ(1−ρ)=U`. The spatial coordinates pull back to `X₀,X₁,ρ`. -/
def binaryLineChartEquiv : (R) ≃ₐ[K] (B) := by
  let f := binaryLineToChart U hu
  let g := aevalTower (lineToSpatial U hu) (fun i : Fin 2 ↦ (j) (X i.castSucc))
  have fx (i : Fin 3) : f ((j) (X i)) = (z) i := (binaryLineToChart_mk U hu (X i)).trans (aeval_X _ _)
  apply AlgEquiv.ofAlgHom f g
  · apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · let C₀ := IsScalarTower.toAlgHom K (S) (B)
      have eq : (f.comp g).comp C₀ = C₀ := by
        apply binaryLineHom_ext U hu
        change f (g (C (rho U false))) = C (rho U false)
        rw [show g (C (rho U false)) = (j) (X 2) from (aevalTower_C ..).trans (lineToSpatial_rho U hu),fx]
        rfl
      exact fun a ↦ DFunLike.congr_fun eq a
    · intro i
      change f (g (X i)) = X i
      rw [show g (X i) = (j) (X i.castSucc) from aevalTower_X ..,fx]
      fin_cases i <;> rfl
  · apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (D))
    apply MvPolynomial.ringHom_ext
    · exact fun a ↦ (g.comp f).commutes a
    · intro i
      change g (f ((j) (X i))) = (j) (X i)
      rw [fx]
      fin_cases i
      · apply aevalTower_X
      · apply aevalTower_X
      · exact (aevalTower_C ..).trans (lineToSpatial_rho U hu)

theorem binaryLineChartEquiv_mk (F : Poly K 3) :
    binaryLineChartEquiv U hu ((j) F) = aeval (z) F := binaryLineToChart_mk U hu F

/-- The scalar on the line chart clears the original denominator exactly. -/
theorem binaryLineScalar_relation : (rho U false * (1-rho U false)) * (lambda U false : S) = algebraMap K (S) U := by
  rw [relation]
  change algebraMap K (S) U * ((lambda U false)⁻¹ : (S)ˣ) * (lambda U false : S) = _
  rw [mul_assoc,Units.inv_mul,mul_one]

/-- The regular binary phase written on the actual ratio plane. -/
def binaryLinePhase (Q : Poly K 2) (w : Vec K 3) : (B) :=
  C (lambda U false : S) * MvPolynomial.map (algebraMap K (S)) Q +
    (algebraMap K (B) (w 0)*X 0 + algebraMap K (B) (w 1)*X 1 - algebraMap K (B) (w 2)*C (rho U false))

variable {k : Type} [Field k] (P : Poly k 2) (u : k) (nz : u ≠ 0) (w : Vec (Alg k) 3)
local notation "u₀" => algebraMap k (Alg k) u
local notation "u₁" => (map_ne_zero (algebraMap k (Alg k))).mpr nz
local notation "v₀" => (![X 0,X 1,C (rho (u₀) false)] : Fin 3 → Poly (ratioTorusSource (u₀) false) 2)

/-- The coordinate isomorphism sends the original fraction to `λC+l−κρ`. -/
theorem binaryLineChartEquiv_phase :
    binaryLineChartEquiv (u₀) (u₁) (chartFraction (X (2 : Fin 3)*(1-X 2)) (liftedBinaryNumerator P u w)) =
      binaryLinePhase (u₀) (geometric P) w := by
  let e := binaryLineChartEquiv (u₀) (u₁)
  let s := ratioTorusSource (u₀) false
  let d := (X (2 : Fin 3)*(1-X 2) : Poly (Alg k) 3)
  let incl := algebraMap (Poly (Alg k) 3) (Localization.Away d)
  let a := C (rho (u₀) false) (σ:=Fin 2)
  let t := C (lambda (u₀) false : s) (σ:=Fin 2)
  let m := MvPolynomial.map (σ:=Fin 2) (algebraMap (Alg k) s)
  let coords := (v₀)
  have cubic : aeval coords (jointCubic 0 1 P) = m (geometric P) := by
    let E : Poly (Alg k) 2 →ₐ[Alg k] Poly s 2 := (aeval coords).comp (aeval ![X 0,X 1])
    have eq : E = MvPolynomial.mapAlgHom (Algebra.ofId (Alg k) s) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [E,coords]
    exact DFunLike.congr_fun eq (geometric P)
  have den : e (incl d) = a*(1-a) := by
    rw [binaryLineChartEquiv_mk]
    simp only [d,map_mul,map_sub,map_one,aeval_X]
    rfl
  have scal : a*(1-a)*t = algebraMap (Alg k) (Poly s 2) (u₀) := by
    rw [IsScalarTower.algebraMap_apply (Alg k) s (Poly s 2)]
    simpa only [a,t,MvPolynomial.algebraMap_eq,map_mul,map_sub,map_one] using congrArg (C (σ:=Fin 2)) (binaryLineScalar_relation (u₀))
  have un : IsUnit (e (incl d)) := (IsLocalization.Away.algebraMap_isUnit d).map e
  apply un.mul_left_cancel
  change e (incl d) * e (chartFraction d _) = _
  rw [←map_mul,chartFraction_equation,binaryLineChartEquiv_mk,den]
  simp only [liftedBinaryNumerator,map_mul,map_add,map_sub,map_one,aeval_C,aeval_X]
  change algebraMap (Alg k) (Poly s 2) (u₀) * (aeval coords (jointCubic 0 1 P)) + _ = a * (1-a) * _
  rw [cubic,←scal]
  let l := algebraMap (Alg k) (Poly s 2) (w 0)*X 0 + algebraMap (Alg k) (Poly s 2) (w 1)*X 1 -
    algebraMap (Alg k) (Poly s 2) (w 2)*a
  change (a*(1-a)*t)*m (geometric P)+l*(a*(1-a)) = a*(1-a)*(t*m (geometric P)+l)
  ring

end DimensionGrowth.CubicRatio
