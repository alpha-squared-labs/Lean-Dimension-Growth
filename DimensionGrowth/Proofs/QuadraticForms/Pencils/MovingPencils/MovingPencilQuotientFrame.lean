/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilWeightFrame
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Pull the complete moving-pencil flag back to the particular
arithmetic quotient frame that supplies the box and the monomial weights. -/

public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

/-- Tangential vectors of an intrinsic subspace in the chosen
coordinates of the effective cubic. -/
@[expose] def pencilTangentLift (E : Vec k (m+2) ≃ₗ[k] Vec k m × Vec k 2)
    (V : Submodule k (Vec k m)) : Submodule k (Vec k (m+2)) :=
  V.map (E.symm.toLinearMap.comp (LinearMap.inl k (Vec k m) (Vec k 2)))

theorem mem_pencilTangentLift (E : Vec k (m+2) ≃ₗ[k] Vec k m × Vec k 2)
    (V : Submodule k (Vec k m)) (x : Vec k (m+2)) :
    x∈pencilTangentLift E V ↔ (E x).2=0 ∧ (E x).1∈V := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (E (E.symm (y,0))).2=0 ∧ (E (E.symm (y,0))).1∈V
    rw [E.apply_symm_apply]
    exact ⟨rfl,hy⟩
  · rintro ⟨zero,mem⟩
    refine ⟨(E x).1,mem,E.injective ?_⟩
    change E (E.symm ((E x).1,0))=E x
    rw [E.apply_symm_apply]
    exact Prod.ext rfl zero.symm

theorem pencilTangentLift_dim (E : Vec k (m+2) ≃ₗ[k] Vec k m × Vec k 2) (V : Submodule k (Vec k m)) :
    finrank k (pencilTangentLift E V)=finrank k V := by
  let L := E.symm.toLinearMap.comp (LinearMap.inl k (Vec k m) (Vec k 2))
  have inj : Function.Injective L := fun _ _ h ↦ congrArg Prod.fst (E.symm.injective h)
  exact (Submodule.equivMapOfInjective L inj V).finrank_eq.symm

/-- The weight indices of all normal, cross, residual and radical
columns come from the original number-field quotient frame. -/
theorem Pencil.weightedModelFrame (P : Pencil k m) {G : Poly k (m+2)} (model : P.hasModel G)
    (w : Vec ℝ (m+2)) (W D : Submodule k (Vec k m)) (inside : W ≤ D) :
    ∃ (E : Vec k (m+2) ≃ₗ[k] Vec k m × Vec k 2) (σ : Equiv.Perm (Fin (m+2)))
      (x : Fin (m+2) → Vec k (m+2)),
      (∀ v, eval v G=quad (P.matrix (E v).2) (E v).1 +
        dot (fun i ↦ eval (E v).2 (P.b i)) (E v).1 + eval (E v).2 P.C) ∧
      (∀ i,supportedAtWeight w (w (σ i)) (x i)) ∧ span k (Set.range x)=⊤ ∧
      columnTailSpan x 2=pencilTangentLift E ⊤ ∧
      columnTailSpan x (m+2-finrank k D)=pencilTangentLift E D ∧
      columnTailSpan x (m+2-finrank k W)=pencilTangentLift E W := by
  obtain ⟨L,sur,values⟩ := model
  have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun]) (f:=L)).mpr sur
  let E := LinearEquiv.ofBijective L ⟨bij,sur⟩
  obtain ⟨σ,x,supp,gen,S,D',W'⟩ := movingPencil_weightFrame w (pencilTangentLift E W) (pencilTangentLift E D)
    (pencilTangentLift E ⊤) (Submodule.map_mono inside) (Submodule.map_mono le_top)
  rw [pencilTangentLift_dim,finrank_top,finrank_fin_fun,show m+2-m=2 by omega] at S
  exact ⟨E,σ,x,values,supp,gen,S,by rwa [pencilTangentLift_dim] at D',by rwa [pencilTangentLift_dim] at W'⟩

/-- Transfer the very same geometric pencil from the original equation
to any prescribed arithmetic quotient frame of full effective width. -/
theorem Pencil.hasModel_quotientFrame {K : Type} [Field K] [NumberField K] (P : Pencil (Alg K) m)
    {F : Poly K n} {G : Poly K (m+2)} {w : Vec ℝ (m+2)} {A : ℝ}
    (eff : effective F=m+2) (frame : quotientFrame F A G w) (model : P.hasModel (geometric F)) :
    P.hasModel (geometric G) := by
  obtain ⟨L,onto,values,_⟩ := frame
  let Q := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  have orig : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback ..).symm
  have base : geometric F=linearPullback Q (geometric G) := orig ▸ linearPullback_baseChange _ L G
  have size : finrank (Alg K) (Vec (Alg K) m × Vec (Alg K) 2)=m+2 := by rw [finrank_prod,finrank_fin_fun,finrank_fin_fun]
  have full : effective (geometric G)=m+2 :=
    (effective_baseChange G).trans ((surjectiveQuotient_effective L onto values).symm.trans eff)
  exact (presents_effectiveQuotient_iff size Q (geometricQuotient_surjective L onto)
    (fun x ↦ base ▸ eval_linearPullback Q x (geometric G)) full _).mp model

end DimensionGrowth
