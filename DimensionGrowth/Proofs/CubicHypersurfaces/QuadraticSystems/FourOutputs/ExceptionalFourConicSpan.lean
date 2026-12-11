/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourFibreDimensions
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisTopSpan
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents

/-! The threefold over a nondegenerate zero-y conic has four independent
normal frequency directions, also on a constructible subset of full dimension. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.ExceptionalFour
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

private theorem conic_polynomial_identity (T : Set (Vec k 3)) (big : 3≤affineDim T)
    (α : k) (nα : α≠0) (a b c d u : k)
    (van : ∀ t∈T,(b*t 1+c*t 2-u)*((t 0)^2+α)+α*(a*t 0-d)=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  let Q : Poly k 3 := (C b*X 1+C c*X 2-C u)*(X 0^2+C α)+C α*(C a*X 0-C d)
  have zero : Q=0 := by
    by_contra nz
    have sub : T⊆{t | eval t Q=0} := fun t ht ↦ by simpa [Q] using van t ht
    have cap := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=2) nz))
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) (big.trans cap)
  have val (x y z : k) : (b*y+c*z-u)*(x^2+α)+α*(a*x-d)=0 := by
    simpa [Q] using congrArg (eval (![x,y,z] : Vec k 3)) zero
  have hb : b=0 := (mul_eq_zero.mp (show b*α=0 by linear_combination val 0 1 0-val 0 0 0)).resolve_right nα
  have hc : c=0 := (mul_eq_zero.mp (show c*α=0 by linear_combination val 0 0 1-val 0 0 0)).resolve_right nα
  have ha : a=0 := (mul_eq_zero.mp (show (2*α)*a=0 by linear_combination val 1 0 0-val (-1) 0 0)).resolve_left
    (mul_ne_zero (NeZero.ne (2:k)) nα)
  have hu : u=0 := by linear_combination val 0 0 0-val 1 0 0+α*ha
  exact ⟨ha,hb,hc,(mul_eq_zero.mp (show α*d=0 by linear_combination -val 0 0 0-α*hu)).resolve_left nα⟩

/-- On this conic the affine line slope X/ρ is a polynomial function of the
original endpoint coordinates: the first scalar is U/ρ. Together with Z,W
it gives an injective map to three-space. -/
theorem conic_normalDirections (p : Vec k 4) (U α : k) (py : p 1≠0) (nu : U≠0) (na : α≠0)
    (T : Set (Vec k (4+2))) (bounded : ∃ b,complexity T b) (big : 3≤affineDim T)
    (chart : ∀ q∈T,∃ ρ X Z W : k,ρ≠0 ∧ q=centreChart p U ρ X Z W ∧ X^2=α*ρ*(1-ρ)) :
    outputDirections (front (m:=4) (n:=2)) T=⊤ := by
  let rho : Poly k (4+2) := -X ((1:Fin 4).castAdd 2)*C (p 1)⁻¹
  let axis (i : Fin 4) : Poly k (4+2) := X (i.castAdd 2)+rho*C (p i)
  let P : Fin 3 → Poly k (4+2) := ![axis 0*X ((0:Fin 2).natAdd 4)*C U⁻¹,axis 2,axis 3]
  let read (q : Vec k (4+2)) := fun i ↦ eval q (P i)
  have point (r x z w : k) (nr : r≠0) : read (centreChart p U r x z w)=![x/r,z,w] := by
    let q := centreChart p U r x z w
    have head (i : Fin 4) : q (i.castAdd 2)=(![x,0,z,w] : Vec k 4) i-r*p i := Fin.append_left _ _ i
    have rat : eval q rho=r := by
      simp only [rho,map_mul,map_neg,eval_X,eval_C,head]
      change -(0-r*p 1)*(p 1)⁻¹=r
      simp [py]
    have ax (i : Fin 4) : eval q (axis i)=(![x,0,z,w] : Vec k 4) i := by simp [axis,rat,head]
    have tail : q ((0:Fin 2).natAdd 4)=U/r := Fin.append_right _ _ (0:Fin 2)
    change (fun i ↦ eval q (P i))=_
    funext i;fin_cases i
    · change eval q (axis 0*X ((0:Fin 2).natAdd 4)*C U⁻¹)=x/r
      simp only [map_mul,eval_X,eval_C,ax,tail,cons_val_zero]
      field_simp
    · exact ax 2
    · exact ax 3
  have recover (r x : k) (nr : r≠0) (eq : x^2=α*r*(1-r)) :
      r*((x/r)^2+α)=α := by field_simp;linear_combination eq
  have inj : Set.InjOn read T := by
    rintro q hq q' hq' same
    obtain ⟨r,x,z,w,nr,rfl,e⟩ := chart q hq
    obtain ⟨s,y,t,v,ns,rfl,f⟩ := chart q' hq'
    rw [point _ _ _ _ nr,point _ _ _ _ ns] at same
    have h : x/r=y/s := congrFun same 0
    have eq := recover r x nr e
    have eq' := recover s y ns f
    rw [←h] at eq'
    have unit : (x/r)^2+α≠0 := fun zero ↦ na (by simpa only [zero,mul_zero] using eq.symm)
    obtain rfl : r=s := mul_right_cancel₀ unit (eq.trans eq'.symm)
    obtain rfl : x=y := (div_left_inj₀ nr).mp h
    rw [show z=t from congrFun same 1,show w=v from congrFun same 2]
  have projection := constructible_fibre_dimension T bounded P (e:=0) fun y ↦
    dimAtMost_zero_of_finite (Set.Subsingleton.finite fun q h q' h' ↦ inj h.1 h'.1 ((funext h.2).trans (funext h'.2).symm))
  have full : 3≤affineDim (read '' T) := by simpa only [Nat.cast_zero,add_zero] using big.trans projection
  let W := outputDirections (front (m:=4) (n:=2)) T
  have nonempty : T.Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at big
    exact (by decide : ¬(3:WithBot ℕ∞)≤⊥) big
  obtain ⟨q₀,h₀⟩ := nonempty
  have dead : coordinateAnnihilator W=⊥ := by
    apply le_antisymm _ bot_le
    intro l hl
    let u := dot l (front (n:=2) q₀)
    have level (q) (hq : q∈T) : dot l (front (n:=2) q)=u := by
      have h := (mem_coordinateAnnihilator W l).mp hl _ (Submodule.subset_span ⟨q,hq,q₀,h₀,rfl⟩)
      exact sub_eq_zero.mp ((dotProduct_sub ..).symm.trans h)
    have ident (t) (ht : t∈read '' T) :
        (l 2*t 1+l 3*t 2-u)*((t 0)^2+α)+α*(l 0*t 0-dot l p)=0 := by
      obtain ⟨q,hq,rfl⟩ := ht
      obtain ⟨r,x,z,w,nr,rfl,eq⟩ := chart q hq
      have lev := level _ hq
      have head : front (n:=2) (centreChart p U r x z w)=(![x,0,z,w] : Vec k 4)-r • p := funext (Fin.append_left _ _)
      rw [head] at lev
      have linear : l 0*x+l 2*z+l 3*w-r*dot l p=u := by
        change l ⬝ᵥ (_-r • p)=u at lev
        rw [dotProduct_sub,dotProduct_smul] at lev
        have dl : l ⬝ᵥ (![x,0,z,w] : Vec k 4)=l 0*x+l 2*z+l 3*w := by
          simp only [dotProduct,Fin.sum_univ_four];change l 0*x+l 1*0+l 2*z+l 3*w=_;ring
        rw [dl] at lev
        exact lev
      rw [point _ _ _ _ nr]
      change (l 2*z+l 3*w-u)*((x/r)^2+α)+α*(l 0*(x/r)-dot l p)=0
      have xs : r*(x/r)=x := by field_simp
      linear_combination -((x/r)^2+α)*(-linear) - (l 0*(x/r)-dot l p)*(recover r x nr eq) +
        ((x/r)^2+α)*l 0*xs
    obtain ⟨l0,l2,l3,hp⟩ := conic_polynomial_identity (read '' T) full α na _ _ _ _ _ ident
    have l1 : l 1=0 := (mul_eq_zero.mp (show l 1*p 1=0 by simpa [dot,Fin.sum_univ_four,l0,l2,l3] using hp)).resolve_right py
    change l=0
    funext i;fin_cases i <;> assumption
  have rk := coordinateAnnihilator_rank W
  rw [dead,finrank_bot,add_zero] at rk
  exact Submodule.eq_top_of_finrank_eq (rk.trans (finrank_fin_fun k).symm)

end DimensionGrowth.ExceptionalFour
