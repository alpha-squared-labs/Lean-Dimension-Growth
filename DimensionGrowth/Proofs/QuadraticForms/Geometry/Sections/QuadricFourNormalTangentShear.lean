/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalOriginal
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreGauss

/-! A nonsingular tangential quadratic form removes the mixed term by
a linear shear over the original field. The new homogeneous normal cubic
is the restriction of the original form to the sheared normal space. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [NeZero (2:k)] {n N : ℕ}

theorem shear_mixed {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (M : Mat k N) (sym : M.IsSymm)
    (B : Vec k 4 →ₗ[k] Vec k N) (B' T : Vec k 4 →ₗ[k] Vec k N) (C : Poly k 4)
    (mt : ∀ t,M*ᵥT t=(2:k)⁻¹ • (B t-B' t))
    (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C) :
    ∃ (J : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (D : Poly k 4), D.IsHomogeneous 3 ∧
      (∀ x,(J x).2=(L x).2) ∧ ∀ x t,eval (J.symm (x,t)) F=t 0*quad M x+t 0*dot x (B' t)+eval t D := by
  let S : (Vec k N × Vec k 4) ≃ₗ[k] (Vec k N × Vec k 4) :=
    { toFun := fun p ↦ (p.1+T p.2,p.2)
      invFun := fun p ↦ (p.1-T p.2,p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp
      map_add' := fun x y ↦ by ext <;> simp; abel
      map_smul' := fun a x ↦ by ext <;> simp [smul_add] }
  let J := L.trans S
  let D := linearPullback (J.symm.toLinearMap.comp (LinearMap.inr k (Vec k N) (Vec k 4))) F
  refine ⟨J,D,homogeneous_linearPullback _ hom,fun _ ↦ rfl,fun x t ↦ ?_⟩
  have dd (a b : Vec k N) : dot a b=a ⬝ᵥ b := rfl
  have shift (v : Vec k N) : quad M (v-T t)=quad M v-2*dot (M*ᵥT t) v+quad M (-T t) := by
    have h := DimensionGrowth.translate M sym (c:=1) v (-T t)
    change _ = quad M v-2*((M*ᵥT t) ⬝ᵥ v)+_
    simpa only [dd,mulVec_neg,neg_dotProduct,one_smul,one_pow,one_mul,mul_one,mul_neg,sub_eq_add_neg] using h
  have atZero : eval t D=eval (L.symm (-T t,t)) F := by
    rw [show D=_ from rfl,eval_linearPullback]
    change eval (L.symm (0-T t,t)) F=_
    rw [zero_sub]
  change eval (L.symm (x-T t,t)) F=_
  rw [atZero,model,model,shift,mt]
  simp only [dd,smul_dotProduct,smul_eq_mul,sub_dotProduct,neg_dotProduct,dotProduct_comm (B t) x,dotProduct_comm (B' t) x]
  field_simp
  ring
theorem tangent_shear {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (M : Mat k N) (sym : M.IsSymm) (rank : M.rank=N)
    (B : Vec k 4 →ₗ[k] Vec k N) (C : Poly k 4)
    (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C) :
    ∃ (J : Vec k n ≃ₗ[k] Vec k N × Vec k 4) (D : Poly k 4), D.IsHomogeneous 3 ∧
      (∀ x,(J x).2=(L x).2) ∧ ∀ x t,eval (J.symm (x,t)) F=t 0*quad M x+eval t D := by
  have onto : Function.Surjective M.mulVecLin := mulVec_surjective_iff_rank_eq_card.mpr (by simpa using rank)
  obtain ⟨A,inv⟩ := M.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let T := (2:k)⁻¹ • A.comp B
  have mt (t : Vec k 4) : M*ᵥ T t=(2:k)⁻¹ • B t := by
    change M*ᵥ ((2:k)⁻¹ • A (B t))=_
    rw [mulVec_smul]
    exact congrArg ((2:k)⁻¹ • ·) (LinearMap.congr_fun inv (B t))
  obtain ⟨J,D,dh,same,model'⟩ := shear_mixed hom L M sym B 0 T C (by simpa using mt) model
  refine ⟨J,D,dh,same,fun x t ↦ ?_⟩
  have eq : dot x (0 : Vec k N)=0 := dotProduct_zero _
  simpa only [LinearMap.zero_apply,eq,mul_zero,add_zero] using model' x t

end DimensionGrowth.QuadricFourNormal
