/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveAffineModels

/-! The conic Uλ²=ρ(1−ρ), λ≠0, in the affine parameter t=λ/ρ. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.RatioChart
variable {A : Type} [CommRing A]

theorem conicParam_identity (a : A) (v r : Aˣ)
    (eq : (r:A)*(1-(r:A))=a*(v:A)^2) :
    1+a*((v/r:Aˣ):A)^2 = (↑r⁻¹:A) := by
  apply (r.isUnit.pow 2).mul_left_inj.mp
  have can : ((v/r:Aˣ):A)*(r:A)=(v:A) := congrArg Units.val (div_mul_cancel v r)
  calc
    (1+a*((v/r:Aˣ):A)^2)*(r:A)^2 = (r:A)^2+a*(((v/r:Aˣ):A)*(r:A))^2 := by ring
    _ = (r:A) := by rw [can,←eq];ring
    _ = (↑r⁻¹:A)*(r:A)^2 := by rw [pow_two,←mul_assoc,Units.inv_mul,one_mul]

theorem conicChart_relation (a : A) (t b : Aˣ)
    (eq : (b:A)=1+a*(t:A)^2) : (↑b⁻¹:A)*(1-(↑b⁻¹:A))= a*((t/b:Aˣ):A)^2 := by
  apply (b.isUnit.pow 2).mul_left_inj.mp
  have can : ((t/b:Aˣ):A)*(b:A)=(t:A) := congrArg Units.val (div_mul_cancel t b)
  calc
    (↑b⁻¹:A)*(1-(↑b⁻¹:A))*(b:A)^2 =
        ((↑b⁻¹:A)*(b:A))*((b:A)-(↑b⁻¹:A)*(b:A)) := by ring
    _ = a*(t:A)^2 := by rw [Units.inv_mul,one_mul,eq];ring
    _ = a*((t/b:Aˣ):A)^2*(b:A)^2 := by rw [←can];ring

variable {k : Type} [Field k] (U : k) (hU : U≠0)

/-- On the principal open t(1+Ut²)≠0, the original coordinates are
ρ=1/(1+Ut²) and λ=t/(1+Ut²). -/
def conicEquiv : ratioTorusSource U true ≃ₐ[k] Chart (denom U true) := by
  let d := denom U true
  let L := Chart d
  let S := ratioTorusSource U true
  let td := (chartUnits U true).1.unit
  let b := (chartUnits U true).2.unit
  let v := td/b
  have tb : (b:L)=1+algebraMap k L U*(td:L)^2 := by
    rw [(chartUnits U true).1.unit_spec];exact (chartUnits U true).2.unit_spec
  have rel : (↑b⁻¹:L)*(1-(↑b⁻¹:L))=value U true v := conicChart_relation _ td b tb
  let f := fromCoordinates U true v (↑b⁻¹:L) rel
  let ru := (rhoFactors U hU true).1.unit
  let x := lambda U true / ru
  have rS : (ru:S)=rho U true := (rhoFactors U hU true).1.unit_spec
  have ex : 1+algebraMap k S U*(x:S)^2=(↑ru⁻¹:S) := by
    apply conicParam_identity
    rw [rS]
    exact relation U true
  have valid : IsUnit (aeval (x:S) d) := by
    rw [show d=denom U true from rfl,evalDenom]
    change IsUnit ((x:S)*(1+algebraMap k S U*(x:S)^2))
    rw [ex]
    exact x.isUnit.mul (ru⁻¹).isUnit
  let g := fromParameter d (x:S) valid
  let fU := Units.map f.toRingHom.toMonoidHom
  let gU := Units.map g.toRingHom.toMonoidHom
  have gt : gU td=x := by
    apply Units.ext;change g (td:L)=(x:S)
    rw [(chartUnits U true).1.unit_spec];exact fromParameter_parameter d _ valid
  have gb : gU b=ru⁻¹ := by
    apply Units.ext;change g (b:L)=(↑ru⁻¹:S)
    rw [tb,map_add,map_one,map_mul,g.commutes,map_pow]
    exact (congrArg (fun z : Sˣ ↦ 1+algebraMap k S U*(z:S)^2) gt).trans ex
  have fv : fU (lambda U true)=v := fromCoordinates_lambda U true _ _ rel
  have fr : fU ru=b⁻¹ := by
    apply Units.ext;change f (ru:S)=(↑b⁻¹:L)
    rw [rS];exact fromCoordinates_rho U true _ _ rel
  refine AlgEquiv.ofAlgHom f g (parameter_hom_ext d ?_) (hom_ext U true ?_ ?_)
  · change f (g (parameter d))=parameter d
    rw [show g (parameter d)=(x:S) from fromParameter_parameter d _ valid]
    apply Eq.trans _ (show (td:L)=parameter d from (chartUnits U true).1.unit_spec)
    apply congrArg Units.val (show fU x=td from ?_)
    change fU (lambda U true / ru)=td
    rw [_root_.map_div,fv,fr]
    simp [v, div_eq_mul_inv]
  · change gU (fU (lambda U true))=lambda U true
    rw [fv,show v=td/b from rfl,_root_.map_div,gt,gb]
    simp [x, div_eq_mul_inv]
  · change g (f (rho U true))=rho U true
    rw [←rS]
    apply congrArg Units.val (show gU (fU ru)=ru from ?_)
    rw [fr,map_inv,gb,inv_inv]

end DimensionGrowth.RatioChart
