/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.ThreeSpaceLinearDirections
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import Mathlib.Algebra.MvPolynomial.Funext

/-! The two rank-one alternatives on an affine four-plane of chart matrices.
In one a fixed nonzero point obstructs surjectivity onto the four pivot
coefficients. In the other the graphs sweep a dense open of a hyperplane. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem fixedPoint_obstructs_factor (e : ThreeSpacePivot) (W : Vec k 20)
    (A : Vec k 4 →ₗ[k] Vec k 20) (p : Vec k 9) (nz : p ≠ 0)
    (through : ∀ t, p ∈ chartSection e (W+A t)) (U : Vec k 4 →ₗ[k] Vec k 4)
    (onto : Function.Surjective U) (v : Vec k 5) (nv : v ≠ 0)
    (form : ∀ t (i : Fin 4) (j : Fin 5), entryMatrix (A t) i j = U t i * v j) : False := by
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nv
  have base : p ∈ chartSection e W := by simpa using through 0
  obtain ⟨i,ni⟩ : ∃ i : Fin 4, p (e (.inl i)) ≠ 0 := by
    by_contra! zero
    apply nz
    funext m
    obtain ⟨m,rfl⟩ := e.surjective m
    cases m with
    | inl i => exact zero i
    | inr j => simpa only [zero, zero_mul, Finset.sum_const_zero, Pi.zero_apply] using (base j).symm
  obtain ⟨t,eq⟩ := onto (Pi.single i 1)
  have extra : ∑ a, p (e (.inl a))*entryMatrix (A t) a j = 0 := by
    have h := through t j
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,base j] at h
    simpa only [entryMatrix,Matrix.of_apply,add_eq_left] using h
  have vanish : p (e (.inl i))*v j = 0 := by
    simpa [form,eq,Pi.single_apply,ite_mul,mul_ite] using extra
  exact (mul_ne_zero ni nj) vanish

private theorem commonFunctional_sweeps_hyperplane [IsAlgClosed k] [Infinite k]
    (e : ThreeSpacePivot) (W : Vec k 20) (A : Vec k 4 →ₗ[k] Vec k 20)
    (F : Poly k 9) (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (van : ∀ t, ∀ y ∈ chartSection e (W+A t), eval y F = 0)
    (u : Vec k 4) (nu : u ≠ 0) (V : Vec k 4 →ₗ[k] Vec k 5) (inj : Function.Injective V)
    (form : ∀ t (i : Fin 4) (j : Fin 5), entryMatrix (A t) i j = u i * V t j) : False := by
  let head : Vec k 8 →ₗ[k] Vec k 4 := LinearMap.pi fun i ↦ LinearMap.proj (i.castAdd 4)
  let tailMap : Vec k 8 →ₗ[k] Vec k 4 := LinearMap.pi fun i ↦ LinearMap.proj (i.natAdd 4)
  let incl : Vec k 5 →ₗ[k] Vec k 9 := LinearMap.pi fun a ↦
    Sum.elim (fun _ ↦ (0 : Vec k 5 →ₗ[k] k)) (fun j ↦ LinearMap.proj j) (e.symm a)
  let J := ((chartSectionMap e W).comp head) + ((incl.comp V).comp tailMap)
  have left (z : Vec k 8) (i : Fin 4) : J z (e (.inl i)) = head z i := by
    simp [J,incl,chartSectionMap,chartVector]
  have right (z : Vec k 8) (j : Fin 5) :
      J z (e (.inr j)) = (∑ i, head z i * entryMatrix W i j) + V (tailMap z) j := by
    simp [J,incl,chartSectionMap,chartVector,Matrix.vecMul,dotProduct]
  have injective : Function.Injective J := by
    intro z z' eq
    have hh : head z = head z' := funext fun i ↦ (left z i).symm.trans ((congrFun eq _).trans (left z' i))
    have tt : tailMap z = tailMap z' := by
      apply inj
      funext j
      have h := (right z j).symm.trans ((congrFun eq _).trans (right z' j))
      rw [hh] at h
      exact add_left_cancel h
    funext i
    exact Fin.addCases (m := 4) (n := 4) (motive := fun j ↦ z j = z' j) (congrFun hh) (congrFun tt) i
  obtain ⟨_,⟨z₀,rfl⟩,proper⟩ := irreducibleCubic_properHyperplane F hom irr (LinearMap.range J)
    ((LinearMap.finrank_range_of_inj injective).trans (finrank_fin_fun k))
  let f := (dotProductEquiv k (Fin 4) u).comp head
  let L := functionalPolynomial f
  have linear (z : Vec k 8) : eval z L = ∑ i, head z i*u i := by
    rw [show L = _ from rfl,eval_functionalPolynomial]
    change ∑ i, u i*head z i = _
    simp only [mul_comm]
  have nonzero : L ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
    let s : Vec k 8 := Fin.append (Pi.single i (1:k)) (0 : Vec k 4)
    have hs : head s = Pi.single i 1 := funext fun _ ↦ Fin.append_left _ _ _
    intro zero
    have h := linear s
    rw [zero,map_zero,hs] at h
    exact hi (by simpa [Pi.single_apply,ite_mul] using h.symm)
  have nz : linearPullback J F ≠ 0 := fun h ↦ proper ((eval_linearPullback J z₀ F).symm.trans (h ▸ map_zero _))
  obtain ⟨z,good⟩ : ∃ z : Vec k 8, eval z (L*linearPullback J F) ≠ 0 := by
    by_contra! all
    exact (mul_ne_zero nonzero nz) (MvPolynomial.funext fun z ↦ (all z).trans (map_zero _).symm)
  rw [map_mul,eval_linearPullback,mul_ne_zero_iff] at good
  let a := eval z L
  let t := a⁻¹ • tailMap z
  have on : J z ∈ chartSection e (W+A t) := by
    intro j
    rw [right]
    simp only [left,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    congr 1
    change ∑ i, head z i * entryMatrix (A t) i j = _
    calc
      _ = (∑ i, head z i*u i)*V t j := by simp only [form,← mul_assoc,Finset.sum_mul]
      _ = a*(a⁻¹*V (tailMap z) j) := by rw [← linear]; simp [t,a]
      _ = _ := by rw [← mul_assoc,mul_inv_cancel₀ good.1,one_mul]
  exact good.2 (van t _ on)

/-- An injectively parametrized affine four-plane of normalized minors cannot
represent three-spaces through a fixed point on an irreducible cubic sevenfold. -/
theorem threeSpaceLinear_notOnCubic [IsAlgClosed k] [CharZero k] (e : ThreeSpacePivot)
    (p : Vec k 9) (np : p ≠ 0) (F : Poly k 9) (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (W : Vec k 20) (A : Vec k 4 →ₗ[k] Vec k 20) (inj : Function.Injective A)
    (z : Vec k 6561) (T : Vec k 4 →ₗ[k] Vec k 6561)
    (linear : ∀ t, threeSpaceMinorVector e (W+A t) = z+T t)
    (through : ∀ t, p ∈ chartSection e (W+A t))
    (van : ∀ t, ∀ y ∈ chartSection e (W+A t), eval y F = 0) : False := by
  rcases threeSpaceLinear_commonFactor A inj (threeSpaceLinear_minors e W A z T linear) with
    ⟨u,V,nu,iv,form⟩ | ⟨U,v,su,nv,form⟩
  · exact commonFunctional_sweeps_hyperplane e W A F hom irr van u nu V iv form
  · exact fixedPoint_obstructs_factor e W A p np through U su v nv form

end DimensionGrowth
