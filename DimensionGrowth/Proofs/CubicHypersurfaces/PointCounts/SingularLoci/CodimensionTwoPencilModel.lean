/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import Mathlib.LinearAlgebra.Projection

/-! The two normal first polars of a cubic containing a linear space.
The matrix pencil, the binary quadratics, and the binary cubic are
obtained by expansion in an actual linear frame. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m n : ℕ}

/-- Complete the given coordinates on the span by two normal directions. -/
theorem codimensionTwoSpan_frame (L : Vec k m →ₗ[k] Vec k n) (inj : Function.Injective L)
    (width : m+2=n) :
    ∃ (N : Vec k 2 →ₗ[k] Vec k n) (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k n),
      ∀ x t, E (x,t) = L x+N t := by
  let u := LinearEquiv.ofInjective L inj
  obtain ⟨V,comp⟩ := L.range.exists_isCompl
  let split := L.range.prodEquivOfIsCompl V comp
  have rank : finrank k V = 2 := by
    have sum := split.finrank_eq
    rw [Module.finrank_prod,LinearMap.finrank_range_of_inj inj,finrank_fin_fun,finrank_fin_fun] at sum
    omega
  let w := (finBasisOfFinrankEq k V rank).equivFun.symm
  let E := (u.prodCongr w).trans split
  exact ⟨V.subtype.comp w.toLinearMap,E,fun _ _ ↦ rfl⟩

/-- In each fixed evaluation point the first polar is a linear
functional of the original direction, including rectangular frames. -/
theorem evalPolar_directionCoordinates (F : Poly k n) (L : Vec k m →ₗ[k] Vec k n)
    (v : Vec k n) (x : Vec k m) :
    eval v (polar F (L x)) = ∑ i, x i * eval v (polar F (L (Pi.single i 1))) := by
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  let f := ((aeval (R := k) v).toLinearMap.comp D).comp L
  change f x = ∑ i, x i * f (Pi.single i 1)
  calc
    _ = f (∑ i, (Pi.basisFun k (Fin m)).repr x i • (Pi.basisFun k (Fin m)) i) :=
      congrArg f ((Pi.basisFun k (Fin m)).sum_repr x).symm
    _ = _ := by simp

/-- The two matrices represent the normal quadrics on the tangent
coordinates. The identity holds in the original ambient space. -/
theorem codimensionTwoSpan_framedPencil [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k m →ₗ[k] Vec k n) (N : Vec k 2 →ₗ[k] Vec k n)
    (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k n) (coords : ∀ x t, E (x,t) = L x+N t)
    (van : ∀ x, eval (L x) F = 0) :
    ∃ P : Pencil k m, (∀ x t, eval (E (x,t)) F =
      quad (P.matrix t) x + dot (fun i ↦ eval t (P.b i)) x + eval t P.C) ∧
      ∀ t x, quad (P.matrix t) x = eval (L x) (polar F (N t)) := by
  let q (i : Fin 2) := linearPullback L (polar F (N (Pi.single i 1)))
  let b (i : Fin m) := linearPullback N (polar F (L (Pi.single i 1)))
  let A (i : Fin 2) := (2:k)⁻¹ • quadricHessian k m (q i)
  have spec (i : Fin 2) := quadricHessian_spec (homogeneous_linearPullback L
    (cubicPolar_homogeneous hom (N (Pi.single i 1))))
  have values (i : Fin 2) (x : Vec k m) :
      quad (A i) x = eval (L x) (polar F (N (Pi.single i 1))) := by
    change x ⬝ᵥ ((2:k)⁻¹ • _) *ᵥ x = _
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,show x ⬝ᵥ _ *ᵥ x = _ from (spec i).2.2 x,
      inv_mul_cancel_left₀ (NeZero.ne (2:k))]
    exact eval_linearPullback ..
  let P : Pencil k m := ⟨A 0,A 1,(spec 0).1.smul _,(spec 1).1.smul _,b,
    fun i ↦ homogeneous_linearPullback N (cubicPolar_homogeneous hom _),
    linearPullback N F,homogeneous_linearPullback N hom⟩
  have pencil (t : Vec k 2) (x : Vec k m) : quad (P.matrix t) x = eval (L x) (polar F (N t)) := by
    calc
      _ = t 0*quad (A 0) x+t 1*quad (A 1) x := by
        change x ⬝ᵥ (t 0 • A 0+t 1 • A 1) *ᵥ x = t 0*(x ⬝ᵥ A 0 *ᵥ x)+t 1*(x ⬝ᵥ A 1 *ᵥ x)
        simp only [add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,smul_eq_mul]
      _ = _ := by rw [values,values,evalPolar_directionCoordinates F N (L x) t,Fin.sum_univ_two]
  have linear (t : Vec k 2) (x : Vec k m) : dot (fun i ↦ eval t (b i)) x = eval (N t) (polar F (L x)) := by
    rw [evalPolar_directionCoordinates F L (N t) x]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [b,eval_linearPullback,mul_comm]
  refine ⟨P,?_,pencil⟩
  intro x t
  change eval (E (x,t)) F = quad (P.matrix t) x + dot (fun i ↦ eval t (b i)) x + eval t (linearPullback N F)
  rw [coords,cubic_add_polars hom,van,zero_add,pencil,linear,eval_linearPullback]
  ring

theorem codimensionTwoSpan_pencilModel [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Vec k m →ₗ[k] Vec k n) (N : Vec k 2 →ₗ[k] Vec k n)
    (E : (Vec k m × Vec k 2) ≃ₗ[k] Vec k n) (coords : ∀ x t, E (x,t) = L x+N t)
    (van : ∀ x, eval (L x) F = 0) :
    ∃ P : Pencil k m, P.hasModel F ∧
      ∀ t x, quad (P.matrix t) x = eval (L x) (polar F (N t)) := by
  obtain ⟨P,form,polar⟩ := codimensionTwoSpan_framedPencil hom L N E coords van
  refine ⟨P,⟨E.symm.toLinearMap,E.symm.surjective,?_⟩,polar⟩
  intro v
  exact (congrArg (fun z ↦ eval z F) (E.apply_symm_apply v)).symm.trans (form (E.symm v).1 (E.symm v).2)

end DimensionGrowth
