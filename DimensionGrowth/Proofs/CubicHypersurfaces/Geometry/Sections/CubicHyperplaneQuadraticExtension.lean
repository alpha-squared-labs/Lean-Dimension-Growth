/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.Combinatorics.Nullstellensatz

/-! Expansion transverse to a ground hyperplane of a cubic. In residue
characteristic above three the expansion is a polynomial identity in all
coordinates, so the same quadratic works over every extension. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- A basis of the hyperplane followed by any transverse vector gives
an exact ground homogeneous quadratic after removing the boundary term. -/
theorem cubic_hyperplaneQuadraticExtension {k : Type} [Field k] [Fintype k] {n : ℕ}
    (char : 3<ringChar k) {F : Poly k (n+1)} (hom : F.IsHomogeneous 3)
    (J : Vec k n →ₗ[k] Vec k (n+1)) (inj : Function.Injective J) (v : Vec k (n+1)) (off : v∉J.range) :
    ∃ (T : Vec k (n+1) ≃ₗ[k] Vec k (n+1)) (D : Poly k (n+1)), D.IsHomogeneous 2 ∧
      (∀ a z,T (Fin.cons a z)=J z+a • v) ∧
      linearPullback T.toLinearMap F = linearPullback (LinearMap.funLeft k k Fin.succ) (linearPullback J F)+X 0*D := by
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let Z := LinearMap.funLeft k k (Fin.succ : Fin n → Fin (n+1))
  let R := J.comp Z
  let P := R+(LinearMap.proj (0:Fin (n+1))).smulRight v
  have read (x) : P x=R x+x 0 • v := rfl
  have pi : Function.Injective P := (injective_iff_map_eq_zero P).mpr fun x hx ↦ by
    rw [read,add_eq_zero_iff_neg_eq] at hx
    have zero : x 0=0 := by
      by_contra nonzero
      have member : x 0 • v∈J.range := hx ▸ J.range.neg_mem (LinearMap.mem_range_self J (Z x))
      exact off ((J.range.smul_mem_iff nonzero).mp member)
    rw [zero,zero_smul,neg_eq_zero] at hx
    have rest := inj (hx.trans J.map_zero.symm)
    funext i
    cases i using Fin.cases with
    | zero => exact zero
    | succ j => exact congrFun rest j
  let T := LinearEquiv.ofBijective P ⟨pi,LinearMap.surjective_of_injective pi⟩
  let l := (dotProductEquiv k (Fin (n+1)) (gradientAt F v)).comp R
  let Y := (X (0:Fin (n+1)) : Poly k (n+1))
  let D := C (eval v F)*Y^2+linearPullback R (polar F v)+Y*functionalPolynomial l
  have linear : Y.IsHomogeneous 1 := isHomogeneous_X k _
  have qh : D.IsHomogeneous 2 := ((by simpa [sq] using (linear.mul linear).C_mul (eval v F) :
    (C (eval v F)*Y^2).IsHomogeneous 2).add (homogeneous_linearPullback R (cubicPolar_homogeneous hom v))).add
      (linear.mul (functionalPolynomial_hom l))
  refine ⟨T,D,qh,fun a z ↦ ?_,?_⟩
  · change J (Z (Fin.cons a z))+((Fin.cons a z : Vec k (n+1)) 0) • v=_
    simp [Z,LinearMap.funLeft]
  have rhs := (homogeneous_linearPullback Z (homogeneous_linearPullback J hom)).add (linear.mul qh)
  have difference := (homogeneous_linearPullback T.toLinearMap hom).sub rhs
  have fieldSize : 3<Fintype.card k := char.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ fun _ ↦ Finset.univ
  · intro i
    exact ((degreeOf_le_totalDegree _ _).trans difference.totalDegree_le).trans_lt (by simpa using fieldSize)
  intro x _
  have smul : polar F (x 0 • v)=x 0 • polar F v := (Fintype.linearCombination k (fun i ↦ pderiv i F)).map_smul _ _
  have lin : eval v (polar F (R x))=l x := (eval_polar_eq_dot_gradient ..).trans (dotProduct_comm ..)
  simp only [map_sub,eval_linearPullback,map_add,map_mul,eval_X,sub_eq_zero]
  change eval (R x+x 0 • v) F=eval (R x) F+x 0*eval x D
  rw [cubic_add_polars hom,hom.eval_smul,smul,smul_eq_C_mul,map_mul,eval_C,
    (cubicPolar_homogeneous hom (R x)).eval_smul,lin]
  simp only [D,Y,map_add,map_mul,map_pow,eval_C,eval_X,eval_linearPullback,eval_functionalPolynomial]
  ring

end DimensionGrowth
