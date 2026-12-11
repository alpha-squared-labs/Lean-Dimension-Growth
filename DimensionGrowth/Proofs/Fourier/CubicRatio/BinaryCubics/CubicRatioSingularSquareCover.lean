/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveAffineModels
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignSheaf

/-! The conic used for the singular ternary cubic is a degree-two finite
étale cover of the original punctured ρ-line, including its ramification
points for the different projection to λ. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.RatioChart
open KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] (U : K) (u : U ≠ 0)
local notation "A" => Chart (denom U false)
local notation "t" => chartT U false
local notation "B" => ratioTorusSource U true

/-- The original ratio denominator divided by U is a unit throughout
the punctured line. -/
def singularConicRadicand : (A)ˣ := (chartUnits U false).1.unit * (chartUnits U false).2.unit / scale U u (A)

local notation "v" => singularConicRadicand U u
local notation "L" => Cover ((v):(A))
local notation "π" => algebraMap (A) (L)
local notation "e" => KummerSign.equation ((v):(A))
local notation "r" => AdjoinRoot.root (e)

theorem singularConicRadicand_spec : algebraMap K (A) U * ((v):(A)) = (t)*(1-(t)) := by
  rw [show algebraMap K (A) U = (scale U u (A) : (A)) from rfl]
  change (↑((scale U u (A)) * (v)) : (A)) = _
  rw [singularConicRadicand,mul_comm,div_mul_cancel]
  exact congrArg₂ (· * ·) (chartUnits U false).1.unit_spec (chartUnits U false).2.unit_spec

theorem singularConicCover_finiteEtale (odd : (2:K) ≠ 0) :
    Algebra.Etale (A) (L) ∧ Nonempty (Module.Basis (Fin 2) (A) (L)) := by
  let : IsDomain (A) := Localization.Away.isDomain (by
    apply mul_ne_zero X_ne_zero
    change 1-(X:K[X]) ≠ 0
    intro eq
    have e₀ := congrArg (Polynomial.eval (0:K)) eq
    simpa using e₀)
  apply cover_finiteEtale _ (v).isUnit
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr odd).map (algebraMap K (A))

/-- The equivalence sends the conic coordinate ρ to the original ratio
coordinate and λ to the distinguished square root of ρ(1−ρ)/U. -/
theorem singularConicCover_coordinates :
    ∃ f : (B) ≃ₐ[K] (L), f (rho U true) = (π) (t) ∧ f (lambda U true : B) = (r) := by
  have square := KummerSign.root_square ((v):(A))
  have uy : IsUnit (r) := by
    apply isUnit_of_dvd_unit (dvd_pow_self _ (by decide : 2 ≠ 0))
    rw [square]
    exact (v).isUnit.map (π)
  let w := uy.unit
  have rel : (π) (t)*(1-(π) (t)) = value U true w := by
    change _ = algebraMap K (L) U * (w:(L))^2
    rw [show (w:(L)) = (r) from uy.unit_spec,square,IsScalarTower.algebraMap_apply K (A) (L)]
    simpa only [map_mul,map_sub,map_one] using (congrArg (π) (singularConicRadicand_spec U u)).symm
  let f := fromCoordinates U true w ((π) (t)) rel
  let z := rho U true
  have line : IsUnit (aeval z (denom U false)) := by rw [evalDenom];exact (rhoFactors U u true).1.mul (rhoFactors U u true).2
  let h := fromParameter (denom U false) z line
  have hz : h (t) = z := fromParameter_parameter _ _ _
  have rad : h ((v):(A)) = (lambda U true : B)^2 := by
    apply (scale U u (B)).isUnit.mul_left_cancel
    have v₁ := congrArg h (singularConicRadicand_spec U u)
    rw [map_mul,h.commutes,map_mul,hz,map_sub,map_one,hz] at v₁
    exact v₁.trans (relation U true)
  have ev : (e).eval₂ h (lambda U true : B) = 0 := by simp [KummerSign.equation,rad]
  let g := AdjoinRoot.liftAlgHom (e) h (lambda U true : B) ev
  have gr : g (r) = (lambda U true : B) := AdjoinRoot.liftAlgHom_root ..
  have gc (a : A) : g ((π) a) = h a := AdjoinRoot.liftAlgHom_of ..
  have fr : f (rho U true) = (π) (t) := fromCoordinates_rho .. 
  have fv : f (lambda U true : B) = (r) := (congrArg Units.val (fromCoordinates_lambda U true w _ rel)).trans uy.unit_spec
  have fg : f.comp h = IsScalarTower.toAlgHom K (A) (L) := parameter_hom_ext _ (by
    change f (h (t)) = (π) (t)
    rw [hz];exact fr)
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_,fr,fv⟩
  · apply AlgHom.toRingHom_injective
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      change f (g ((π) a)) = (π) a
      rw [gc]
      exact DFunLike.congr_fun fg a
    · change f (g (r)) = (r)
      rw [gr,fv]
  · apply hom_ext U true
    · apply Units.ext
      change g (f (lambda U true : B)) = (lambda U true : B)
      rw [fv,gr]
    · change g (f (rho U true)) = rho U true
      rw [fr,gc,hz]

end DimensionGrowth.RatioChart
