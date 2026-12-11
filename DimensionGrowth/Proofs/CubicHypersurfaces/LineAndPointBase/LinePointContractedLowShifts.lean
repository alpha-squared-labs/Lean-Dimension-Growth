/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedNormalRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! On the binary radical plane the rank-two polar condition is proper
already on the normal displacement. One fixed linear functional detects
the residual polar modulo the restricted square. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]

private def residualSlope (G : Poly k 4) (x : Vec k 4) : Vec k 4 →ₗ[k] k :=
  dotProductEquiv k (Fin 4) (gradientAt G x)

omit [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] in
private theorem residualSlope_eval (G : Poly k 4) (z p : Vec k 4) :
    residualSlope G z p=eval z (polar G p) := by
  rw [eval_polar_eq_dot_gradient];exact dotProduct_comm (gradientAt G z) p 

/-- The projection of the full rank-at-most-two Hessian stratum meets
the base-line plane on a single linear subspace of dimension at most one. -/
theorem contractedCriticalShifts (M : NormalForms k 4 4) (gen : M.genericallyFinite)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (J : Vec k 3 →ₗ[k] Vec k 4)
    (inj : Function.Injective J) (inside : U≤J.range) (v : Vec k 3) (nv : v≠0)
    (w : Vec k 4) (plane : ∀ z,M.mapValue (J z)=(v ⬝ᵥ z)^2 • w) (roots : ∀ z,J z∈U ↔ v ⬝ᵥ z=0)
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual)
    (small : dimAtMost (singularCone F) 4) :
    ∃ D : Submodule k (Vec k 4),finrank k D≤1 ∧ ∀ h : Vec k 8,
      (e h).2∈U → (hessian F h).rank≤2 → (e h).2∈D := by
  classical
  obtain ⟨p,hp,proper⟩ := contractedCriticalDirection M J inj v w plane F hom e form small
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
  let x : Vec k 3 := Pi.single i 1
  let q (z : Vec k 3) := (v ⬝ᵥ z)^2
  have qx : q x≠0 := pow_ne_zero _ (by simpa [x] using hi)
  let P (z : Vec k 3) := residualSlope M.residual (J z)
  obtain ⟨t,miss⟩ : ∃ t : Vec k 3,q x*P t (J p)≠q t*P x (J p) := by
    by_contra! all
    apply proper
    refine ⟨P x (J p)/q x,fun z ↦ ?_⟩
    change eval (J z) (polar M.residual (J p))=P x (J p)/q x*q z
    rw [←residualSlope_eval]
    change P z (J p)=_
    field_simp [qx]
    linear_combination all z
  let B := q x • P t-q t • P x
  have nonzero : B (J p)≠0 := sub_ne_zero.mpr miss
  let D := U⊓B.ker
  have strict : D<U := lt_of_le_of_ne inf_le_left (fun eq ↦ nonzero
    ((show J p∈D from eq ▸ (roots p).mpr hp).2))
  refine ⟨D,by have dim := Submodule.finrank_lt_finrank_of_lt strict;omega,?_⟩
  intro h on low
  let u := (e h).2
  refine ⟨on,?_⟩
  by_cases zero : u=0
  · change u∈B.ker
    rw [zero]
    exact B.ker.zero_mem
  obtain ⟨b,eq⟩ := inside on
  have rad := (roots b).mp (eq ▸ on)
  have jac := genericallyFinite_nonzeroJacobian M gen u zero
  have killed := normalModel_lowHessian_restriction M F hom e form h jac low
  have condition (z : Vec k 3) : P z u+q z*dot (e h).1 w=0 := by
    have ker : J z∈(jacobian M.outputs u).mulVecLin.ker := by
      change jacobian M.outputs (e h).2*ᵥJ z=0
      rw [←eq,jacobian_interchange]
      exact contractedRadical_jacobian M J v w plane z b rad
    have val := killed (J z) ker
    rw [plane,show dot (e h).1 ((v ⬝ᵥ z)^2 • w)=q z*dot (e h).1 w from dotProduct_smul ..] at val
    change residualSlope M.residual (J z) u+q z*dot (e h).1 w=0
    rw [residualSlope_eval]
    exact val
  change q x*P t u-q t*P x u=0
  linear_combination q x*condition t-q t*condition x

end DimensionGrowth.LinePoint
