/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveIntegralTaylor
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveStepanovAuxiliary
import Mathlib.Tactic

/-! One-sided Stepanov point count on the affine étale chart of any
integral plane curve. All coefficient bounds and the full Hasse jets
hold in arbitrary characteristic. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical Polynomial PowerSeries
namespace DimensionGrowth

variable {k : Type*} [Field k] [Fintype k]

theorem planeCurve_stepanov_regularChart (F : Poly k 2) (irr : Irreducible F) (A J M : ℕ)
    (low : F.totalDegree*A < Fintype.card k) (jets : M ≤ Fintype.card k)
    (room : M * planeCurveRank F (A+J+2*F.totalDegree*M) < planeCurveRank F A * planeCurveRank F J) :
    M*(Finset.univ.filter (fun p : Vec k 2 ↦ eval p F=0 ∧ eval p (pderiv 1 F)≠0)).card ≤
      F.totalDegree*(A+Fintype.card k*J) := by
  obtain ⟨z,root⟩ := PlaneSeries.implicitPolynomial_root F
  let flow := PlaneSeries.flow F z
  let S := Finset.univ.filter (fun p : Vec k 2 ↦ eval p F=0 ∧ eval p (pderiv 1 F)≠0)
  have centre (p : S) (P : Poly k 2) : PowerSeries.constantCoeff (planeTaylorAt flow p P)=eval p.val P := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,planeTaylorAt_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,PlaneSeries.flow_constant]
  have on (p : S) : planeTaylorAt flow p F=0 := by
    change PowerSeries.mapAlgHom (aeval p.val) (PlaneSeries.flow F z F)=0
    rw [PlaneSeries.flow_equation F z root,PowerSeries.mapAlgHom_apply,PowerSeries.map_C]
    change PowerSeries.C (eval p.val F)=0
    rw [(Finset.mem_filter.mp p.property).2.1,map_zero]
  apply planeCurve_stepanov_multiplicity F irr F.totalDegree A J M flow
    (fun P l ↦ PlaneSeries.flow_degree F P z root l) S centre _ on low jets room
  intro p
  let a := eval p.val (pderiv 1 F)
  let γ := planeTaylorAt flow p.val
  have nz : a≠0 := (Finset.mem_filter.mp p.property).2.2
  have scal (c : k) : γ (C c)=PowerSeries.C c := γ.commutes c
  have x : γ (X 0)=PowerSeries.C (p.val 0)+PowerSeries.C a^2*PowerSeries.X := by
    simp only [γ,planeTaylorAt,AlgHom.comp_apply,flow,PlaneSeries.flow,aeval_X,Matrix.cons_val_zero,
      PowerSeries.mapAlgHom_apply,map_add,map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_C]
    change PowerSeries.C ((aeval p.val) (X 0)) + PowerSeries.C ((aeval p.val) (pderiv 1 F))^2*PowerSeries.X = _
    rw [aeval_X,aeval_eq_eval]
  refine ⟨C ((a^2)⁻¹)*(X 0-C (p.val 0)),?_⟩
  change γ (C ((a^2)⁻¹)*(X 0-C (p.val 0)))=_
  rw [map_mul,map_sub,scal,scal,x,add_sub_cancel_left,←map_pow (PowerSeries.C (R:=k)) a 2,←mul_assoc,←map_mul,
    inv_mul_cancel₀ (pow_ne_zero _ nz),map_one,one_mul]

end DimensionGrowth
