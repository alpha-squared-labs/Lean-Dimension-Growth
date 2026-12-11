/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveAffineModels
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptLocallyClosed

/-! Original ratio coordinates on the affine curve used for compact
base change. On the first chart the stored last coordinate is zero,
while its scalar on the parameter torus is `U/(ρ(1−ρ))`. -/
@[expose] public noncomputable section
namespace DimensionGrowth.RatioChart
set_option quotPrecheck false
set_option autoImplicit false
variable {K : Type} [Field K] (U : K) (nz : U ≠ 0) (c : Bool)
local notation "src" => ratioTorusSource U c

def manuscriptCurvePoints := {p : K × K // p.1*(1-p.1) ≠ 0 ∧ (if c then U*p.2^2=p.1*(1-p.1) else p.2=0)}

def storedScalar (p : manuscriptCurvePoints U c) := if c then p.1.2 else U/(p.1.1*(1-p.1.1))

include nz in
theorem storedScalar_ne (p : manuscriptCurvePoints U c) : storedScalar U c p ≠ 0 := by
  cases c with
  | false => exact div_ne_zero nz p.property.1
  | true =>
    intro eq
    have h := p.property.2
    change U*p.val.2^2=p.val.1*(1-p.val.1) at h
    change p.val.2=0 at eq
    exact p.property.1 (by simpa only [eq,zero_pow (by decide : 2≠0),mul_zero] using h.symm)

def pointScalar (p : manuscriptCurvePoints U c) := Units.mk0 (storedScalar U c p) (storedScalar_ne U nz c p)

theorem pointRelation (p : manuscriptCurvePoints U c) : p.val.1*(1-p.val.1) = value U c (pointScalar U nz c p) := by
  cases c with
  | true => exact p.property.2.symm
  | false =>
    change p.val.1*(1-p.val.1) = U*(U/(p.val.1*(1-p.val.1)))⁻¹
    field_simp [nz,p.property.1]

def pointToRatioMap (p : manuscriptCurvePoints U c) : (src) →ₐ[K] K :=
  fromCoordinates U c (pointScalar U nz c p) p.val.1 (pointRelation U nz c p)

theorem ratioMap_relation (h : (src) →ₐ[K] K) :
    let r := h (rho U c)
    let t := Units.map h.toRingHom.toMonoidHom (lambda U c)
    r*(1-r) = value U c t := by
  have eq := congrArg h (relation U c)
  cases c with
  | false =>
    change h (rho U false)*(1-h (rho U false)) = (algebraMap K K) U * h (↑(lambda U false)⁻¹ : ratioTorusSource U false)
    simpa only [value,Bool.false_eq_true,↓reduceIte,map_mul,map_sub,map_one,AlgHom.commutes] using eq
  | true =>
    change h (rho U true)*(1-h (rho U true)) = (algebraMap K K) U * h (lambda U true : ratioTorusSource U true)^2
    simpa only [value,↓reduceIte,map_mul,map_sub,map_one,map_pow,AlgHom.commutes] using eq

include nz in
theorem ratioMap_nz (h : (src) →ₐ[K] K) : h (rho U c)*(1-h (rho U c)) ≠ 0 := by
  have r := rhoFactors U nz c
  have un := (r.1.mul r.2).map h
  rw [map_mul,map_sub,map_one] at un
  exact un.ne_zero

def ratioMapPoint (h : (src) →ₐ[K] K) : manuscriptCurvePoints U c := by
  refine ⟨(h (rho U c),if c then h (lambda U c : src) else 0),ratioMap_nz U nz c h,?_⟩
  cases c with
  | false => rfl
  | true => exact (ratioMap_relation U true h).symm

theorem ratioMapPoint_scalar (h : (src) →ₐ[K] K) : storedScalar U c (ratioMapPoint U nz c h) = h (lambda U c : src) := by
  cases c with
  | true => rfl
  | false =>
    let t := Units.map h.toRingHom.toMonoidHom (lambda U false)
    have rel := ratioMap_relation U false h
    change h (rho U false)*(1-h (rho U false)) = U*(↑t⁻¹:K) at rel
    change U/(h (rho U false)*(1-h (rho U false))) = (t:K)
    rw [div_eq_iff (ratioMap_nz U nz false h),rel,mul_left_comm,Units.mul_inv,mul_one]

/-- A field-valued point of the ratio-curve algebra is uniquely determined
by the two original stored coordinates, on each of the two charts. -/
def manuscriptCurveEquiv : ((src) →ₐ[K] K) ≃ manuscriptCurvePoints U c where
  toFun := ratioMapPoint U nz c
  invFun := pointToRatioMap U nz c
  left_inv h := by
    apply hom_ext U c
    · rw [show Units.map (pointToRatioMap U nz c (ratioMapPoint U nz c h)).toRingHom.toMonoidHom (lambda U c) = _ from fromCoordinates_lambda U c _ _ (pointRelation U nz c _)]
      apply Units.ext
      exact ratioMapPoint_scalar U nz c h
    · exact fromCoordinates_rho U c _ _ (pointRelation U nz c _)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact fromCoordinates_rho U c _ _ (pointRelation U nz c _)
    · cases c with
      | false => exact p.property.2.symm
      | true => exact congrArg Units.val (fromCoordinates_lambda U true _ _ (pointRelation U nz true p))

end DimensionGrowth.RatioChart
