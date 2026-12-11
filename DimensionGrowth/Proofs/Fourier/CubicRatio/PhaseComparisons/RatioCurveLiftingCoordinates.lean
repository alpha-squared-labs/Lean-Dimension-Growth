/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveAffineModels

/-! Lift the original coordinates of either ratio curve across an injective
algebra map when the original denominator is already invertible. -/
public noncomputable section
namespace DimensionGrowth.RatioChart
set_option autoImplicit false
set_option quotPrecheck false
variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (U : K) (nz : U ≠ 0) (c : Bool)
local notation "Q" => ratioTorusSource U c

theorem value_map (f : A →ₐ[K] B) (v : Aˣ) :
    f (value U c v) = value U c (Units.map f.toRingHom.toMonoidHom v) := by
  cases c
  · change f (algebraMap K A U * (↑v⁻¹:A)) = algebraMap K B U * f (↑v⁻¹:A)
    rw [map_mul,f.commutes]
  · change f (algebraMap K A U * (v:A)^2) = algebraMap K B U * (f (v:A))^2
    rw [map_mul,map_pow,f.commutes]

include nz in
/-- Recover the torus scalar on the no-cover chart and its inverse on the
conic chart from the stored coordinates, with no nontriviality assumption
on either algebra. -/
theorem liftRatioCoordinates (f : A →ₐ[K] B) (inj : Function.Injective f) (h : (Q) →ₐ[K] B)
    (r y : A) (hr : f r = h (rho U c))
    (hy : c = true → f y = h (lambda U c : Q)) (den : IsUnit (r*(1-r))) :
    ∃ g : (Q) →ₐ[K] A, f.comp g = h := by
  let t := Units.map h.toRingHom.toMonoidHom (lambda U c)
  have d : f (r*(1-r)) = value U c t := by
    rw [map_mul,map_sub,map_one,hr,←map_one h,←map_sub,←map_mul,relation,value_map]
  suffices ∃ v : Aˣ, Units.map f.toRingHom.toMonoidHom v = t by
    obtain ⟨v,eq⟩ := this
    have rel : r*(1-r) = value U c v := inj (by rw [value_map,eq,d])
    let g := fromCoordinates U c v r rel
    refine ⟨g,hom_ext U c ?_ ?_⟩
    · apply Units.ext
      change f (g (lambda U c : Q)) = (t:B)
      rw [show g (lambda U c : Q) = (v:A) from congrArg Units.val (fromCoordinates_lambda U c v r rel)]
      exact congrArg Units.val eq
    · change f (g (rho U c)) = _
      rw [show g (rho U c) = r from fromCoordinates_rho U c v r rel,hr]
  cases c with
  | false =>
    refine ⟨scale U nz A / den.unit,?_⟩
    rw [_root_.map_div,div_eq_iff_eq_mul]
    apply Units.ext
    change f (algebraMap K A U) = (t:B) * f (den.unit:A)
    rw [f.commutes,den.unit_spec,d]
    change algebraMap K B U = (t:B)*(algebraMap K B U * (↑t⁻¹:B))
    rw [mul_left_comm,Units.mul_inv,mul_one]
  | true =>
    have fy : f y = (t:B) := hy rfl
    have eq : algebraMap K A U * y^2 = r*(1-r) := inj (by rw [map_mul,map_pow,f.commutes,fy,d];rfl)
    have powunit := (IsUnit.mul_iff.mp (eq.symm ▸ den)).2
    have un : IsUnit y := (isUnit_pow_iff (by decide : 2≠0)).mp powunit
    refine ⟨un.unit,Units.ext ?_⟩
    change f (un.unit:A) = (t:B)
    rw [un.unit_spec,fy]
end DimensionGrowth.RatioChart
