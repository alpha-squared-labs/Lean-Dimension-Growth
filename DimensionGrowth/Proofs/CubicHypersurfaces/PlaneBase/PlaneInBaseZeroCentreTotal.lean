/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroCentreRatio
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre

/-! The two retained endpoint opens force a nonzero shift in the marked
coordinate. The derivative in the first free direction then determines
the scalar U uniquely, without a sum over U in the bound. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k X : Type} [Field k] [AddCommGroup X] [Module k X] {m n : ℕ}

/-- Coordinate chart grouping the free coefficient and quadratic directions
on the marked hyperplane. -/
def planeBaseBoundaryFrame {d : ℕ} (T : ((k × Vec k m) × ((k × Vec k m) × Vec k d)) ≃ₗ[k] Vec k n) :
    (((k × Vec k m) × Vec k d) × (k × Vec k m)) ≃ₗ[k] Vec k n :=
  ({ toFun := fun x ↦ (x.1.1,x.2,x.1.2)
     invFun := fun x ↦ ((x.1,x.2.2),x.2.1)
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl } : _ ≃ₗ[k] _).trans T

variable [Fintype k] [NeZero (2:k)] [NeZero (3:k)]

omit [Fintype k] in
/-- The directional derivative in the distinguished coefficient direction
is exactly the square of the marked displacement. -/
theorem planeBase_headDerivative {d : ℕ}
    (T : ((k × Vec k m) × ((k × Vec k m) × Vec k d)) ≃ₗ[k] Vec k n)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (C : Poly k m) (hC : C.IsHomogeneous 3)
    (G : Mat k d) (Y : Dual k (Vec k n))
    (block : ∀ a (y : k) z u,Y (T (a,(y,z),u))=y ∧ eval (T (a,(y,z),u)) F=
      y*(a.1*y+a.2 ⬝ᵥ z+(2:k)⁻¹*(u ⬝ᵥ G *ᵥ u))+eval z C) (h : Vec k n) :
    dot (gradientAt F h) (T ((1,0),(0,0),0))=(Y h)^2 := by
  obtain ⟨⟨a,⟨⟨y,z⟩,u⟩⟩,rfl⟩ := T.surjective h
  let e : (k × Vec k m) := (1,0)
  have plus : T (a,(y,z),u)+T (e,(0,0),0)=T (a+e,(y,z),u) := by rw [←map_add];congr 1;ext <;> simp
  have minus : T (a,(y,z),u)-T (e,(0,0),0)=T (a-e,(y,z),u) := by rw [←map_sub];congr 1;ext <;> simp
  have grad := MovingEightPair.cubic_direction_difference hom (T (a,(y,z),u)) (T (e,(0,0),0))
  have cz : eval 0 C=0 := by simpa using hC.eval_smul (0:k) 0
  rw [plus,minus,(block _ _ _ _).2,(block _ _ _ _).2,(block _ _ _
    _).2,zero_mul,zero_add,cz,zero_add] at grad
  rw [(block _ _ _ _).1,show dot (gradientAt F _) (T (e,(0,0),0))=dot (T (e,(0,0),0))
    (gradientAt F _) from dotProduct_comm ..]
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  simp only [e,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,add_zero,sub_zero] at grad
  linear_combination -grad

omit [NeZero (2:k)] [NeZero (3:k)] in
/-- Partitioning the original masked nonopposite piece by U is exact
even at shifts for which no U contributes. -/
theorem planeBase_zeroCentrePartition (ψ : AddChar k ℂ) (F : Poly k n) (Y : Dual k (Vec k n))
    (h w : Vec k n) :
    scalarPiece ψ F {x | Y x≠0} (fun _ x b r ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)=0) h w =
    ∑ U : k, scalarPiece ψ F {x | Y x≠0}
      (fun _ x b r ↦ b*r*(b+r)≠0 ∧ b*r/(b+r)=U ∧ Y (x+(r/(b+r)) • h)=0) h w := by
  classical
  unfold scalarPiece phaseSum
  rw [←Finset.mul_sum]
  apply congrArg ((Fintype.card k:ℂ)⁻¹^2*·)
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Set.mem_ofPred_eq]
  by_cases ends : appendMask {x | Y x≠0} h x <;> by_cases scal : b*r*(b+r)≠0 <;>
    by_cases centre : Y (x+(r/(b+r)) • h)=0 <;> simp [ends,scal,centre] <;> simp_all

end DimensionGrowth
