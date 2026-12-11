/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.LinearAlgebra.Projection

/-! Comparing a geometric free plane with a larger block containing it.
The quotient coordinates use the original parameters and a complement
to the free plane inside the larger block. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n f h s t : ℕ}

theorem endpointContainingBlock_frame
    (R : Vec k n ≃ₗ[k] (Vec k (f+h) × Vec k s)) (U : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (inside : ∀ a, (R (U.symm (a,0))).2 = 0) :
    ∃ (j : Vec k (f+h) ≃ₗ[k] (Vec k f × Vec k h)) (N : (Vec k s × Vec k h) ≃ₗ[k] Vec k t),
      (∀ a, R.symm (j.symm (a,0),0) = U.symm (a,0)) ∧
      ∀ x y, (U (R.symm (j.symm (0,y),x))).2 = N (x,y) := by
  let I := (LinearMap.fst k (Vec k (f+h)) (Vec k s)).comp
    ((U.symm.trans R).toLinearMap.comp (LinearMap.inl k (Vec k f) (Vec k t)))
  have inc (a) : R (U.symm (a,0)) = (I a,0) := Prod.ext rfl (inside a)
  have injects : Function.Injective I := by
    intro a b eq
    exact congrArg Prod.fst (U.symm.injective (R.injective ((inc a).trans
      ((congrArg (fun z : Vec k (f+h) ↦ (z,0)) eq).trans (inc b).symm))))
  let i := LinearEquiv.ofInjective I injects
  obtain ⟨V,comp⟩ := I.range.exists_isCompl
  let split := I.range.prodEquivOfIsCompl V comp
  have rk : finrank k V = h := by
    have sum := split.finrank_eq
    rw [Module.finrank_prod,LinearMap.finrank_range_of_inj injects,finrank_fin_fun,finrank_fin_fun] at sum
    omega
  let w := (Module.finBasisOfFinrankEq k V rk).equivFun
  let j := split.symm.trans (i.symm.prodCongr w)
  have free (a) : j.symm (a,0) = I a := by
    change split (i a,w.symm 0) = I a
    rw [map_zero]
    change I a + 0 = I a
    rw [add_zero]
  let H := (j.symm.toLinearMap.comp (LinearMap.inr k (Vec k f) (Vec k h))).comp (LinearMap.snd k (Vec k s) (Vec k h))
  let P := (LinearMap.snd k (Vec k f) (Vec k t)).comp
    ((R.symm.trans U).toLinearMap.comp (H.prod (LinearMap.fst k (Vec k s) (Vec k h))))
  have on (x y) : P (x,y) = (U (R.symm (j.symm (0,y),x))).2 := rfl
  have pinj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨x,y⟩ hp
    let a := (U (R.symm (j.symm (0,y),x))).1
    have all : U (R.symm (j.symm (0,y),x)) = (a,0) := Prod.ext rfl hp
    have phys := congrArg (fun z ↦ R (U.symm z)) all
    rw [U.symm_apply_apply,R.apply_symm_apply,inc,←free] at phys
    exact Prod.ext (congrArg Prod.snd phys) (congrArg (fun z : Vec k f × Vec k h ↦ z.2)
      (j.symm.injective (congrArg Prod.fst phys)))
  have eq : finrank k (Vec k s × Vec k h) = finrank k (Vec k t) := by
    have a := U.finrank_eq
    have b := R.finrank_eq
    simp only [Module.finrank_prod,finrank_fin_fun] at a b ⊢
    omega
  let N := LinearEquiv.ofBijective P ⟨pinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp pinj⟩
  refine ⟨j,N,fun a ↦ ?_,fun x y ↦ (on x y).symm⟩
  rw [free,←inc,R.symm_apply_apply]

def endpointExchangeFactors {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] : ((X × Y) × Z) ≃ₗ[k] ((X × Z) × Y) where
  toFun w := ((w.1.1,w.2),w.1.2)
  invFun w := ((w.1.1,w.2),w.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reorder the original base coordinates, the scalar, and the geometric
fibre coordinates. The scalar remains the last coordinate of the target. -/
def endpointContainingBlock_incidenceFrame (N : (Vec k s × Vec k h) ≃ₗ[k] Vec k t) :
    Vec k ((s+1)+h) ≃ₗ[k] Vec k (t+1) :=
  (((splitEndpointCoordinates k (s+1) h).trans ((splitEndpointCoordinates k s 1).prodCongr (LinearEquiv.refl k _))).trans
    endpointExchangeFactors).trans ((N.prodCongr (LinearEquiv.refl k _)).trans (splitEndpointCoordinates k t 1).symm)

theorem endpointContainingBlock_incidenceCoordinates (N : (Vec k s × Vec k h) ≃ₗ[k] Vec k t)
    (z : Vec k (s+1)) (y : Vec k h) :
    let J := endpointContainingBlock_incidenceFrame N
    front (J (Fin.append z y)) = N (front z,y) ∧ J (Fin.append z y) (Fin.last t) = z (Fin.last s) := by
  intro J
  have split : splitEndpointCoordinates k (s+1) h (Fin.append z y) = (z,y) :=
    Prod.ext (funext (Fin.append_left z y)) (funext (Fin.append_right z y))
  let z' : Vec k (t+1) := Fin.append (N (front z,y)) (back z)
  have eq : J (Fin.append z y) = z' := by
    simp only [J,endpointContainingBlock_incidenceFrame,LinearEquiv.trans_apply,split]
    rfl
  rw [eq]
  exact ⟨funext (Fin.append_left _ _),Fin.append_right (i := (0:Fin 1)) ..⟩

end DimensionGrowth
