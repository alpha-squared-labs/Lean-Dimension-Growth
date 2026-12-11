/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingRational
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisTopSpan
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceShapes

/-! The three-dimensional ordinary ruling in the single-line count with surface image, in the unchanged
two-endpoint variables. The same chart applies to the quadric and the cubic
surface images and to every smaller retained endpoint mask. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling
variable {k : Type} [Field k]

/-- The normal three-plane and the output two-plane in the original coordinates. -/
structure Chart (M : NormalForms k 4 4) where
  A : Vec k 3 →ₗ[k] Vec k 4
  J : Vec k 2 →ₗ[k] Vec k 4
  normal_injective : Function.Injective A
  output_injective : Function.Injective J
  formula : ∀ x, M.mapValue (A x)=J ![(x 0)^2,x 0*x 1]

namespace Chart
variable {M : NormalForms k 4 4} (c : Chart M)

def displacement : Vec k 4 := c.A ![1,0,0]

def parameters (μ η : k) (x : Vec k 3) : Vec k (4+2) :=
  Fin.append (c.A x) ![(μ*x 1-η*(x 0+1))/(x 0*x 1),(-μ*x 1+η*x 0)/((x 0+1)*x 1)]

theorem translate (x : Vec k 3) : c.A x+c.displacement=c.A ![x 0+1,x 1,x 2] := by
  rw [displacement,←map_add]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Both scalar values are determined by the actual two vector equations. -/
theorem endpoint_parameters {μ η : k} (ne : η≠0) {z : Vec k (4+2)}
    (hz : z∈twoEndpointFiber M c.displacement (c.J ![μ,η]))
    (onRuling : front (n:=2) z∈LinearMap.range c.A) :
    ∃ x : Vec k 3,x 0≠0 ∧ x 0+1≠0 ∧ x 1≠0 ∧ z=c.parameters μ η x := by
  obtain ⟨x,tx⟩ := onRuling
  obtain ⟨_,n₀,n₁,eq⟩ := hz
  rw [←tx,c.translate,c.formula,c.formula] at eq
  have scalar := c.output_injective (show c.J ((back (m:=4) (n:=2) z 0) • ![(x 0)^2,x 0*x 1]+
      (back (m:=4) (n:=2) z 1) • ![(x 0+1)^2,(x 0+1)*x 1])=c.J (-![μ,η]) by rw [map_add,map_smul,map_smul,map_neg];simpa using eq)
  have e₀ := congrFun scalar 0
  have e₁ := congrFun scalar 1
  dsimp at e₀ e₁
  have nₗ : x 0≠0 := by
    intro h
    apply n₀
    rw [←tx,c.formula,h]
    simp
    exact (congrArg c.J (show (![0,0] : Vec k 2)=0 by ext i;fin_cases i <;> rfl)).trans c.J.map_zero
  have plus : x 0+1≠0 := by
    intro h
    apply n₁
    rw [←tx,c.translate,c.formula]
    simp [h]
    exact (congrArg c.J (show (![0,0] : Vec k 2)=0 by ext i;fin_cases i <;> rfl)).trans c.J.map_zero
  have nu : x 1≠0 := by
    rintro h
    simp [h] at e₁
    exact ne e₁
  have b : back (m:=4) z 0=(μ*x 1-η*(x 0+1))/(x 0*x 1) := by
    apply (eq_div_iff (mul_ne_zero nₗ nu)).mpr
    linear_combination -(x 1)*e₀+(x 0+1)*e₁
  have r : back (m:=4) z 1=(-μ*x 1+η*x 0)/((x 0+1)*x 1) := by
    apply (eq_div_iff (mul_ne_zero plus nu)).mpr
    linear_combination (x 1)*e₀-(x 0)*e₁
  refine ⟨x,nₗ,plus,nu,funext fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left j => exact (congrFun tx j).symm.trans (Fin.append_left ..).symm
  | right j =>
    simp only [parameters,Fin.append_right]
    fin_cases j <;> first | exact b | exact r

private def den (k : Type) [Field k] : Poly k 3 := X 0*(X 0+1)*X 1

private def numerators (μ η : k) : Fin (4+2) → Poly k 3 :=
  Fin.append (fun i ↦ linearPullback c.A (X i)*den k)
    ![(C μ*X 1-C η*(X 0+1))*(X 0+1),(-C μ*X 1+C η*X 0)*X 0]

private theorem den_value (x : Vec k 3) : eval x (den k)=x 0*(x 0+1)*x 1 := by simp [den]

private theorem chart_value (μ η : k) (x : Vec k 3) (nl : x 0≠0) (np : x 0+1≠0) (nu : x 1≠0) :
    (fun i ↦ eval x (c.numerators μ η i)/eval x (den k))=c.parameters μ η x := by
  have nz := mul_ne_zero (mul_ne_zero nl np) nu
  funext i
  cases i using Fin.addCases with
  | left j => simp [numerators,parameters,den_value,eval_linearPullback,nz]
  | right j =>
    simp only [numerators,parameters,Fin.append_right,den_value]
    fin_cases j <;> simp <;> field_simp [nl,np,nu]

/-- All defined chart values lie in every three-dimensional component
of any retained subset of the ordinary-ruling endpoint incidence. -/
theorem parameters_mem_component [Infinite k] {μ η : k} (ne : η≠0) (S C : Set (Vec k (4+2)))
    (inside : S⊆twoEndpointFiber M c.displacement (c.J ![μ,η]))
    (onRuling : ∀ z∈S,front (n:=2) z∈LinearMap.range c.A) (top : topComponent S C 3)
    (x : Vec k 3) (nl : x 0≠0) (np : x 0+1≠0) (nu : x 1≠0) : c.parameters μ η x∈C := by
  have nx : eval x (den k)≠0 := (den_value x).trans_ne (mul_ne_zero (mul_ne_zero nl np) nu)
  have ng : den k≠0 := fun h ↦ nx (by rw [h,map_zero])
  rw [←c.chart_value μ η x nl np nu]
  refine rationalParameters_mem_topComponent (c.numerators μ η) (den k) ng S C ?_ top x nx
  intro z hz
  obtain ⟨y,ly,py,uy,eq⟩ := c.endpoint_parameters ne (inside hz) (onRuling z hz)
  exact ⟨y,(den_value y).trans_ne (mul_ne_zero (mul_ne_zero ly py) uy),(c.chart_value μ η y ly py uy).trans eq.symm⟩

end Chart
end DimensionGrowth.SingleLineOrdinaryRuling
