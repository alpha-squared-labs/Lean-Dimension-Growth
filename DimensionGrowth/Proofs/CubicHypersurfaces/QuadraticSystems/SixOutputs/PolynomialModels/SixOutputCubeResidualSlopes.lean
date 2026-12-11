/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisMoving

/-! Slopes of the two masked endpoints give an affine coordinate on each
nonzero slope difference. Both scalar moments become affine functions
in that coordinate. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixOutputCube
open SixOutputPureAxis
variable {k : Type} [Field k]

def gap (P W V U : k) := P*U-V*W
def left (P W u a : k) := (W-(a+u)*P)/u
def mass (V U u a : k) := (U-V*(a+u))/u
def shiftedMass (V U u a : k) := (V*a-U)/u
def scalars (P W V U u a : k) : k × k :=
  (mass V U u a/(left P W u a)^2,shiftedMass V U u a/(left P W u a+P)^2)

def openMask (P W V U u a : k) : k :=
  let x := left P W u a
  let B := mass V U u a
  let J := shiftedMass V U u a
  x*(x+P)*B*J*(B*(x+P)^2+J*x^2)

def coordinates (P W x w : k) := ((w+W)/(x+P)-w/x,w/x)

theorem read_endpoints (P W V U b r x w : k) (ng : gap P W V U≠0) (ok : allowed P W V U b r x w) :
    let u := (coordinates P W x w).1
    let a := (coordinates P W x w).2
    u≠0 ∧ openMask P W V U u a≠0 ∧ left P W u a=x ∧ (scalars P W V U u a)=(b,r) ∧ a*x=w := by
  intro u a
  obtain ⟨ns,hx,hh,ht,e₀,e₁⟩ := ok
  have a₀ : a*x=w := div_mul_cancel₀ _ hx
  have a₁ : (a+u)*(x+P)=w+W := by
    change (w/x+((w+W)/(x+P)-w/x))*(x+P)=_
    rw [add_sub_cancel,div_mul_cancel₀ _ hh]
  have m₀ : (b*x^2)*a+(r*(x+P)^2)*(a+u)= -U := by
    linear_combination e₁ + b*x*a₀+r*(x+P)*a₁
  have ng' : u≠0 := by
    intro h
    apply ng
    rw [h,add_zero] at a₁ m₀
    dsimp [gap]
    linear_combination P*m₀-a*P*e₀+V*a₁-V*a₀
  have eqx : left P W u a=x := by
    apply (div_eq_iff ng').mpr
    linear_combination a₀-a₁
  have eB : mass V U u a=b*x^2 := by
    apply (div_eq_iff ng').mpr
    linear_combination m₀-(a+u)*e₀
  have eJ : shiftedMass V U u a=r*(x+P)^2 := by
    apply (div_eq_iff ng').mpr
    linear_combination a*e₀-m₀
  have flat : b*x^2*(x+P)^2+r*(x+P)^2*x^2=(b+r)*x^2*(x+P)^2 := by ring
  refine ⟨ng',?_,eqx,?_,a₀⟩
  · dsimp only [openMask]; rw [eqx,eB,eJ,flat]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hh)
      (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul ns)) (pow_ne_zero _ hx)))
      (mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul ns)) (pow_ne_zero _ hh)))
      (mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul ns) (pow_ne_zero _ hx)) (pow_ne_zero _ hh))
  · simp [scalars,eqx,eB,eJ,hx,hh]

theorem make_endpoints (P W V U u a : k) (ng : gap P W V U≠0) (nu : u≠0) (ok : openMask P W V U u a≠0) :
    let x := left P W u a
    let b := (scalars P W V U u a).1
    let r := (scalars P W V U u a).2
    allowed P W V U b r x (a*x) ∧ coordinates P W x (a*x)=(u,a) := by
  intro x b r
  let B := mass V U u a
  let J := shiftedMass V U u a
  change x*(x+P)*B*J*(B*(x+P)^2+J*x^2)≠0 at ok
  obtain ⟨⟨⟨⟨hx,hh⟩,nB⟩,nJ⟩,ns⟩ := (by simpa only [mul_ne_zero_iff] using ok :
    (((x≠0 ∧ x+P≠0) ∧ B≠0) ∧ J≠0) ∧ B*(x+P)^2+J*x^2≠0)
  have bval : b*x^2=B := div_mul_cancel₀ _ (pow_ne_zero _ hx)
  have rval : r*(x+P)^2=J := div_mul_cancel₀ _ (pow_ne_zero _ hh)
  have nb : b≠0 := div_ne_zero nB (pow_ne_zero _ hx)
  have nr : r≠0 := div_ne_zero nJ (pow_ne_zero _ hh)
  have nsum : b+r≠0 := by
    intro h; apply ns
    rw [←bval,←rval]
    linear_combination x^2*(x+P)^2*h
  have A : (a+u)*(x+P)=a*x+W := by dsimp [x,left];field_simp [nu];ring
  have M₀ : B+J= -V := by dsimp [B,J,mass,shiftedMass];field_simp [nu];ring
  have M₁ : B*a+J*(a+u)= -U := by dsimp [B,J,mass,shiftedMass];field_simp [nu];ring
  have g : u*(B*(x+P)+J*x)=gap P W V U := by
    dsimp [B,J,x,mass,shiftedMass,left,gap];field_simp [nu];ring
  have nt : b*x+r*(x+P)≠0 := by
    intro zero;apply ng;rw [←g,←bval,←rval]
    linear_combination u*x*(x+P)*zero
  refine ⟨⟨mul_ne_zero (mul_ne_zero nb nr) nsum,hx,hh,nt,by rwa [bval,rval],?_⟩,?_⟩
  · rw [←A]; linear_combination M₁+a*bval+(a+u)*rval
  · dsimp only [coordinates]
    rw [←A,mul_div_cancel_right₀ _ hh,mul_div_cancel_right₀ _ hx,add_sub_cancel_left]

variable [Fintype k]

def sumOver (ψ : AddChar k ℂ) (P W V U : k) (f : k → k → k → k → k) :=
  ∑ b : k,∑ r : k,∑ x : k,∑ w : k,if allowed P W V U b r x w then ψ (f b r x w) else 0

theorem slope_sum (ψ : AddChar k ℂ) (P W V U : k) (ng : gap P W V U≠0) (f : k → k → k → k → k) :
    sumOver ψ P W V U f = ∑ u : k,∑ a : k, if u≠0 ∧ openMask P W V U u a≠0 then
      ψ (f (scalars P W V U u a).1 (scalars P W V U u a).2 (left P W u a) (a*left P W u a)) else 0 := by
  let S := univ.filter (fun v : k × k × k × k ↦ allowed P W V U v.1 v.2.1 v.2.2.1 v.2.2.2)
  let T := univ.filter (fun v : k × k ↦ v.1≠0 ∧ openMask P W V U v.1 v.2≠0)
  let F (v : k × k × k × k) := ψ (f v.1 v.2.1 v.2.2.1 v.2.2.2)
  let G (v : k × k) := ψ (f (scalars P W V U v.1 v.2).1 (scalars P W V U v.1 v.2).2 (left P W v.1 v.2) (v.2*left P W v.1 v.2))
  have eq : ∑ v∈S,F v=∑ v∈T,G v := by
    apply sum_bij' (fun v _ ↦ coordinates P W v.2.2.1 v.2.2.2) (fun v _ ↦ ((scalars P W V U v.1 v.2).1,
      (scalars P W V U v.1 v.2).2,left P W v.1 v.2,v.2*left P W v.1 v.2))
    · rintro ⟨b,r,x,w⟩ h
      obtain ⟨hu,hm,_⟩ := read_endpoints P W V U b r x w ng (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,hu,hm⟩
    · rintro ⟨u,a⟩ h
      obtain ⟨nu,hm⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,(make_endpoints P W V U u a ng nu hm).1⟩
    · rintro ⟨b,r,x,w⟩ h
      obtain ⟨_,_,ex,es,ew⟩ := read_endpoints P W V U b r x w ng (mem_filter.mp h).2
      simp only [ex,es,ew]
    · rintro ⟨u,a⟩ h
      obtain ⟨nu,hm⟩ := (mem_filter.mp h).2
      exact (make_endpoints P W V U u a ng nu hm).2
    · rintro ⟨b,r,x,w⟩ h
      obtain ⟨_,_,ex,es,ew⟩ := read_endpoints P W V U b r x w ng (mem_filter.mp h).2
      simp only [F,G,ex,es,ew]
  simpa only [S,T,F,G,sum_filter,Fintype.sum_prod_type,sumOver] using eq

end DimensionGrowth.SixOutputCube
