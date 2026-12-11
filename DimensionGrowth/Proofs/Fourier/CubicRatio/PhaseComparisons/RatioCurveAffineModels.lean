/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveChartCoordinates

/-! Principal-open models in the coordinates of the count with a plane in the base and the
six-variable regular-pencil count. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.RatioChart
variable {k : Type} [Field k] (U : k) (hU : U≠0)

def scale (A : Type) [CommRing A] [Algebra k A] : Aˣ := Units.map (algebraMap k A) (Units.mk0 U hU)
@[simp] theorem scale_val (A : Type) [CommRing A] [Algebra k A] :
    ((scale U hU A : Aˣ):A)=algebraMap k A U := rfl

def denom (c : Bool) : k[X] := X * (if c then 1+C U*X^2 else 1-X)

theorem evalDenom {A : Type} [CommRing A] [Algebra k A] (c : Bool) (t : A) :
    aeval t (denom U c)=t*(if c then 1+algebraMap k A U*t^2 else 1-t) := by
  cases c <;> simp [denom]

private theorem atParameter (c : Bool) : IsUnit (aeval (parameter (denom U c)) (denom U c)) := by
  have eq : (aeval (parameter (denom U c)) : k[X] →ₐ[k] Chart (denom U c)).toRingHom =
      algebraMap k[X] (Chart (denom U c)) := by
    apply Polynomial.ringHom_ext (fun a ↦ ?_) (aeval_X _)
    exact (aeval_C _ _).trans (IsScalarTower.algebraMap_apply k k[X] _ a)
  exact (RingHom.congr_fun eq _).symm ▸ IsLocalization.Away.algebraMap_isUnit (denom U c)

abbrev chartT (c : Bool) := parameter (denom U c)

theorem chartUnits (c : Bool) : IsUnit (chartT U c) ∧
    IsUnit (if c then 1+algebraMap k (Chart (denom U c)) U*(chartT U c)^2 else 1-chartT U c) := by
  have h := atParameter U c
  rw [evalDenom] at h
  exact IsUnit.mul_iff.mp h

include hU in
theorem rhoFactors (c : Bool) :
    IsUnit (rho U c) ∧ IsUnit (1-rho U c) := by
  apply IsUnit.mul_iff.mp
  rw [relation]
  cases c
  · exact (scale U hU _).isUnit.mul ((lambda U false)⁻¹).isUnit
  · exact (scale U hU _).isUnit.mul ((lambda U true).isUnit.pow _)

/-- On the first chart, the inverse torus coordinate is ρ(1−ρ)/U. -/
def lineEquiv : ratioTorusSource U false ≃ₐ[k] Chart (denom U false) := by
  let d := denom U false
  let L := Chart d
  let t := chartT U false
  let td := (chartUnits U false).1.unit
  let b := (chartUnits U false).2.unit
  let a := scale U hU L
  let v := a / (td*b)
  have rel : t*(1-t)=value U false v := by
    change t*(1-t)=↑a*↑v⁻¹
    have hu : a * v⁻¹ = td*b := by
      dsimp only [v]
      rw [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm a, mul_assoc,inv_mul_cancel,mul_one]
    calc
      t*(1-t) = (↑(td*b):L) := by
        change t*(1-t)=(td:L)*(b:L)
        rw [(chartUnits U false).1.unit_spec,(chartUnits U false).2.unit_spec]
        rfl
      _ = _ := congrArg Units.val hu.symm
  let f := fromCoordinates U false v t rel
  let r := rho U false
  have valid : IsUnit (aeval r d) := by
    rw [show d=denom U false from rfl,evalDenom]
    exact (rhoFactors U hU false).1.mul (rhoFactors U hU false).2
  let g := fromParameter d r valid
  have gr : g t = r := fromParameter_parameter d r valid
  have fr : f r = t := fromCoordinates_rho U false v t rel
  refine AlgEquiv.ofAlgHom f g (parameter_hom_ext d (by change f (g t)=t; rw [gr,fr])) (hom_ext U false ?_ ?_)
  · apply Units.ext
    change g (f (lambda U false : ratioTorusSource U false)) = _
    have fv : f (lambda U false : ratioTorusSource U false)=(v:L) :=
      congrArg Units.val (fromCoordinates_lambda U false v t rel)
    rw [fv]
    have relS := relation U false
    change r*(1-r)=algebraMap k _ U*↑(lambda U false)⁻¹ at relS
    have gm : g ((td*b:Lˣ):L)=r*(1-r) := by
      change g ((td:L)*(b:L))=_
      rw [show (td:L)=t from (chartUnits U false).1.unit_spec,
        show (b:L)=1-t from (chartUnits U false).2.unit_spec,map_mul,map_sub,map_one,gr]
    let m := Units.map g.toRingHom.toMonoidHom (td*b)
    have em : (m : ratioTorusSource U false) = r*(1-r) := gm
    have eq : Units.map g.toRingHom.toMonoidHom v = lambda U false := by
      change Units.map g.toRingHom.toMonoidHom (a/(td*b))=_
      rw [_root_.map_div, div_eq_iff_eq_mul]
      apply Units.ext
      change g (a:L)=↑(lambda U false)*(m : ratioTorusSource U false)
      rw [em,relS,show (a:L)=algebraMap k L U from rfl,g.commutes]
      calc
        algebraMap k _ U = algebraMap k _ U * ((lambda U false : ratioTorusSource U false)*↑(lambda U false)⁻¹) := by rw [Units.mul_inv,mul_one]
        _ = _ := by ring
    exact congrArg Units.val eq
  · change g (f r)=r
    rw [fr,gr]

end DimensionGrowth.RatioChart
