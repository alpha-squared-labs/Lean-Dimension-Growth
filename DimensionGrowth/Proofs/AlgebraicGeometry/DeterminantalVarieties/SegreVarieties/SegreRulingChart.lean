/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingRational
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters

/-! The rational chart of the critical ruling and the coefficient map
in the original eight frequency coordinates. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private def rulingDenom (k : Type) [Field k] : Poly k 3 := X 0*(X 0+1)*X 1

private def rulingNumerators (s : Bool) (P Y V : Vec k 2) : Fin (4+2) → Poly k 3 :=
  let a (i : Fin 2) : Poly k 3 := X 0*C (P i)
  let b (i : Fin 2) : Poly k 3 := X 1*C (V i)+X 2*C (Y i)
  let normal : Fin 4 → Poly k 3 := if s then ![b 0,b 1,a 0,a 1] else ![a 0,a 1,b 0,b 1]
  Fin.append (fun i ↦ normal i*rulingDenom k) ![-(1+X 2)*(X 0+1),X 2*X 0]

private theorem rulingChart_value (s : Bool) (P Y V : Vec k 2) (l d t : k)
    (nl : l≠0) (np : l+1≠0) (nd : d≠0) :
    (fun i ↦ eval ![l,d,t] (rulingNumerators s P Y V i)/eval ![l,d,t] (rulingDenom k))=
      segreRulingParam s P Y V l d t := by
  have dg : eval ![l,d,t] (rulingDenom k)=l*(l+1)*d := by simp [rulingDenom]
  have openD : l*(l+1)*d≠0 := mul_ne_zero (mul_ne_zero nl np) nd
  funext i
  cases i using Fin.addCases with
  | left j =>
    simp only [rulingNumerators,segreRulingParam,Fin.append_left,map_mul,dg,mul_div_cancel_right₀ _ openD]
    cases s <;> fin_cases j <;> simp [segreAxisBlocks]
  | right j =>
    simp only [rulingNumerators,segreRulingParam,Fin.append_right,dg]
    fin_cases j <;> simp <;> field_simp [nl,np,nd]

/-- Every defined value of the actual three-parameter chart lies on
each three-dimensional component of the shared-factor endpoint fibre. -/
theorem segreRuling_parameters_mem_component [Infinite k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (s : Bool) (P Y V : Vec k 2) (np : P≠0)
    (ind : segreRulingDet V Y≠0) (C : Set (Vec k (4+2)))
    (top : topComponent (twoEndpointFiber M (segreAxisBlocks s P Y) (segreRulingTensor s P V)) C 3)
    (l d t : k) (nl : l≠0) (plus : l+1≠0) (nd : d≠0) : segreRulingParam s P Y V l d t∈C := by
  have ev (u w h : k) : eval ![u,w,h] (rulingDenom k)=u*(u+1)*w := by simp [rulingDenom]
  have nz : eval ![l,d,t] (rulingDenom k)≠0 := (ev ..).trans_ne (mul_ne_zero (mul_ne_zero nl plus) nd)
  rw [←rulingChart_value s P Y V l d t nl plus nd]
  have ng : rulingDenom k≠0 := fun h ↦ nz (by rw [h,map_zero])
  refine rationalParameters_mem_topComponent (rulingNumerators s P Y V) (rulingDenom k) ng _ C ?_ top ![l,d,t] nz
  intro z hz
  obtain ⟨u,w,h,nu,pu,nw,rfl⟩ := segreRuling_endpoint_parameters M tensor s P Y V np ind hz
  exact ⟨![u,w,h],(ev ..).trans_ne (mul_ne_zero (mul_ne_zero nu pu) nw),rulingChart_value s P Y V u w h nu pu nw⟩

/-- In the original coefficient map, the coefficient of Y in the
first binary output block is t(t+1)/d. -/
theorem segreRuling_coefficientFormula (M : NormalForms k 4 4) (tensor : ∀ x,M.mapValue x=segreFourValues x)
    (s : Bool) (P Y V : Vec k 2) (l d t : k) (plus : l+1≠0) (nd : d≠0) :
    segreEndpointCoefficients M (segreAxisBlocks s P Y) (segreRulingParam s P Y V l d t)=
      Fin.append (segreRulingTensor s P (t • V+(t*(t+1)/d) • Y)) (segreAxisBlocks s (l • P) (d • V+t • Y)) := by
  let T := segreAxisBlocks s (l • P) (d • V+t • Y)
  let scalars : Vec k 2 := ![-(1+t)/(l*d),t/((l+1)*d)]
  have h : front (n:=2) (segreRulingParam s P Y V l d t)=T := funext (Fin.append_left T scalars)
  have r : back (m:=4) (segreRulingParam s P Y V l d t) 1=t/((l+1)*d) := Fin.append_right T scalars 1
  rw [segreEndpointCoefficients,h,r,tensor]
  apply congrArg (fun q : Vec k 4 ↦ Fin.append q T)
  cases s <;> funext i <;> fin_cases i <;> simp [T,segreRulingTensor,segreFourValues,segreAxisBlocks]
    <;> field_simp [plus,nd] <;> ring

end DimensionGrowth
