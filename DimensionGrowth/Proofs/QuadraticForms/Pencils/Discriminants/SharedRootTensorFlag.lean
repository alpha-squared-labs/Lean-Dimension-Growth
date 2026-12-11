/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootBinaryChart

/-! A common-root pencil with its actual intermediate plane and the
common kernel of both tangential outputs. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

def sharedRootTensorFlag {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (E S T H : Submodule k (Vec k n)) : Prop :=
  E≤S ∧ S≤H ∧ T≤H ∧ finrank k H+1=n ∧
    ∃ (L : H →ₗ[k] Vec k 2) (u : S →ₗ[k] Vec k 2),
    Function.Surjective L ∧ Function.Surjective u ∧
    (∀ x : H, L x=0 ↔ x.val∈S) ∧ (∀ x : H, L x 1=0 ↔ x.val∈T) ∧
    (∀ s : S, u s=0 ↔ s.val∈E) ∧
    ∀ (s : S) (x y : H), x.val ⬝ᵥ hessian F s.val *ᵥ y.val =
      L x ⬝ᵥ binarySymmetricEntries (sharedRootMatrix *ᵥ u s) *ᵥ L y

/-- The kernel of the two independent tangential outputs has
codimension two inside the span S. -/
theorem sharedRootTensor_kernelRank {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    {E S T H : Submodule k (Vec k n)} (flag : sharedRootTensorFlag F E S T H) :
    finrank k E+2=finrank k S := by
  obtain ⟨es,_,_,_,_,u,_,onto,_,_,ku,_⟩ := flag
  have ker : u.ker.map S.subtype=E := by
    ext x
    exact ⟨fun ⟨s,hs,h⟩ ↦ h ▸ (ku s).mp hs,fun h ↦ ⟨⟨x,es h⟩,(ku _).mpr h,rfl⟩⟩
  have rank := u.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,←Submodule.finrank_map_subtype_eq,ker] at rank
  omega

end DimensionGrowth
