/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FullImageFiniteFibres
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.QuaternaryVeroneseImage
import Mathlib.Tactic

/-! The generically finite and ternary-square alternatives for six
independent quaternary quadrics over the field of the presentation. -/

public noncomputable section
open Module
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

/-- In the ternary-square alternative every attained affine fibre contains
an entire rational affine line in the four original normal variables. -/
theorem quaternarySquare_fibres_infinite (M : NormalForms k 4 6)
    (L : Vec k 4 →ₗ[k] Vec k 3) (T : Vec k 6 ≃ₗ[k] Vec k 6)
    (square : ∀ x,T (M.mapValue x)=sixTernarySquare (L x)) (x : Vec k 4) :
    (M.fiber (M.mapValue x)).Infinite := by
  have rank := L.finrank_range_add_finrank_ker
  have cap := L.range.finrank_le
  simp only [finrank_fin_fun] at rank cap
  have positive : 0<finrank k L.ker := by omega
  let _ : Nontrivial L.ker := finrank_pos_iff.mp positive
  obtain ⟨v,nv⟩ := exists_ne (0 : L.ker)
  have nz : (v : Vec k 4)≠0 := fun eq ↦ nv (Subtype.ext eq)
  let f (a : k) := x+a • (v:Vec k 4)
  have injective : Function.Injective f := fun _ _ h ↦ smul_left_injective k nz (add_left_cancel h)
  apply (Set.infinite_range_of_injective injective).mono
  rintro _ ⟨a,rfl⟩
  change M.mapValue (f a)=M.mapValue x
  apply T.injective
  rw [square,square]
  simp only [f,map_add,map_smul,LinearMap.mem_ker.mp v.property,smul_zero,add_zero]

/-- Failure of generic finiteness is equivalent to a split surjective
three-coordinate quotient of the complete ternary square. In the other
case the principal open of finite fibres is in the six output variables. -/
theorem sixQuaternary_not_genericallyFinite_iff (M : NormalForms k 4 6) :
    ¬M.genericallyFinite ↔
      ∃ (L : Vec k 4 →ₗ[k] Vec k 3) (E : Vec k 3 →ₗ[k] Vec k 4) (T : Vec k 6 ≃ₗ[k] Vec k 6),
        (∀ t,L (E t)=t) ∧ ∀ x,T (M.mapValue x)=sixTernarySquare (L x) := by
  constructor
  · intro failure
    apply sixQuaternary_smallRank_square M
    intro x
    by_contra! large
    exact failure (normalForms_genericallyFinite_of_rank M ⟨x,by omega⟩)
  · rintro ⟨L,_,T,_,square⟩ ⟨g,⟨x,hx⟩,openFibres⟩
    exact quaternarySquare_fibres_infinite M L T square x (openFibres (M.mapValue x) hx)

end DimensionGrowth
