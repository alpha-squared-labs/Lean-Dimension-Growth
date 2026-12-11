/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineExceptionalFrequencies
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! Fourier orthogonality for the zero residual polynomial. Removing the
origin of the plane costs one character, and removing the two forbidden
ratios costs at most two characters. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

/-- Away from the three exceptional linear conditions, the zero
polynomial phase has magnitude at most twice the three-dimensional
grid, including all omitted origins and ratios. -/
theorem baseLineEndpointPhase_zeroSum (G : Poly k 4) (p : Vec k 4) (Γ : Vec k 2 →ₗ[k] Vec k 6)
    (c : Vec k 6) (zero : baseLineEndpointPhase G p Γ c=0) (l : Vec k 4) (ψ : AddChar k ℂ)
    (nontriv : ψ≠1) (active : l 2≠0 ∨ l 3≠0 ∨ dot l p≠0) :
    ‖∑ z ∈ (Finset.univ : Finset (Vec k 2)).erase 0, ∑ ρ ∈ ((Finset.univ : Finset k).erase 0).erase 1,
      ∑ σ ∈ (Finset.univ : Finset k).erase 0, ψ (dot l (baseLineCoordinates k z-ρ • p) +
        σ*eval ![z 0,z 1,ρ] (baseLineEndpointPhase G p Γ c))‖ ≤ 2*(Fintype.card k:ℝ)^3 := by
  classical
  let S := (Finset.univ : Finset (Vec k 2)).erase 0
  let D := (Finset.univ : Finset k).erase 0
  let R := D.erase 1
  let q := (Fintype.card k:ℝ)
  let u : Vec k 2 := ![l 2,l 3]
  let d := -(dot l p)
  let Z := ∑ z ∈ S, ψ (dot u z)
  let V := ∑ r ∈ R, ψ (r*d)
  have phase (z : Vec k 2) (r : k) : dot l (baseLineCoordinates k z-r • p)=dot u z+r*d := by
    change l ⬝ᵥ (baseLineCoordinates k z-r • p)=_
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    have plane : l ⬝ᵥ baseLineCoordinates k z=dot u z := by simp [baseLineCoordinates,dot,dotProduct,u,Fin.sum_univ_succ]
    rw [plane]
    change dot u z-r*dot l p=dot u z+r*(-dot l p)
    ring
  have cap {ι : Type} [Fintype ι] (A : Finset ι) (f : ι→k) :
      ‖∑ a ∈ A,ψ (f a)‖≤(Fintype.card ι:ℝ) := by
    apply (norm_sum_le ..).trans
    simpa only [AddChar.norm_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
      (show (A.card:ℝ)≤Fintype.card ι from Nat.cast_le.mpr (Finset.card_le_univ A))
  have zCap : ‖Z‖≤q^2 := by simpa [q,Fintype.card_pi] using cap S (dot u)
  have vCap : ‖V‖≤q := cap R (fun r ↦ r*d)
  have dc : (D.card:ℝ)≤q := Nat.cast_le.mpr (Finset.card_le_univ D)
  have qOne : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have linear :
      ‖∑ z ∈ S,∑ r ∈ R,∑ _σ ∈ D,ψ (dot u z+r*d)‖=(D.card:ℝ)*‖Z‖*‖V‖ := by
    have fact : (∑ z ∈ S,∑ r ∈ R,∑ _σ ∈ D,ψ (dot u z+r*d))=(D.card:ℂ)*Z*V := by
      simp only [Z,V,AddChar.map_add_eq_mul,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [fact,norm_mul,norm_mul,Complex.norm_natCast]
  simp only [zero,map_zero,mul_zero,add_zero,phase]
  rw [linear]
  by_cases nz : u=0
  · have nd : d≠0 := by
      have u₂ : l 2=0 := congrFun nz 0
      have u₃ : l 3=0 := congrFun nz 1
      exact neg_ne_zero.mpr ((active.resolve_left (not_not.mpr u₂)).resolve_left (not_not.mpr u₃))
    have all : (∑ r : k, ψ (r*d))=0 := by
      simpa only [nd,ite_false,Nat.cast_zero] using AddChar.sum_mulShift d (AddChar.IsPrimitive.of_ne_one nontriv)
    have erase₀ := (Finset.univ.sum_erase_add (fun r : k ↦ ψ (r*d)) (Finset.mem_univ 0)).trans all
    have erase₁ := D.sum_erase_add (fun r : k ↦ ψ (r*d)) (show 1∈D by simp [D])
    have eq : V = -1-ψ d := by
      change V+ψ (1*d)=_ at erase₁
      simp only [zero_mul,AddChar.map_zero_eq_one] at erase₀
      rw [one_mul,show (∑ r ∈ D,ψ (r*d))= -1 from eq_neg_of_add_eq_zero_left erase₀] at erase₁
      exact eq_sub_of_add_eq erase₁
    have small : ‖V‖≤2 := eq ▸ (norm_sub_le (-1:ℂ) (ψ d)).trans_eq (by norm_num [AddChar.norm_apply])
    exact (mul_le_mul (mul_le_mul dc zCap (norm_nonneg _) (zero_le_one.trans qOne)) small
      (norm_nonneg _) (by positivity [zero_le_one.trans qOne])).trans_eq (by ring)
  · have all : (∑ z : Vec k 2,ψ (dot u z))=0 := by rw [sum_char_dot ψ nontriv,ite_eq_right nz]
    have erase := (Finset.univ.sum_erase_add (fun z : Vec k 2 ↦ ψ (dot u z)) (Finset.mem_univ 0)).trans all
    have eq : Z= -1 := eq_neg_of_add_eq_zero_left (by
      change Z+ψ (dot u 0)=0 at erase
      rwa [show dot u 0=0 from dotProduct_zero _,AddChar.map_zero_eq_one] at erase)
    have zOne : ‖Z‖=1 := by simp [eq]
    rw [zOne,mul_one]
    apply (mul_le_mul dc vCap (norm_nonneg _) (zero_le_one.trans qOne)).trans
    change q*q≤2*q^3
    nlinarith [mul_le_mul_of_nonneg_right qOne (sq_nonneg q),sq_nonneg q]

end DimensionGrowth
