/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The radical of the restriction of the residual quadratic is the
dual of the given transverse coordinates. This pairing uses the
original field, including when the binary quadratic factor is nonsplit. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

/-- The pairing sends a radical direction to its functional on the original
quotient. Every functional has a unique radical direction realizing it. -/
theorem planeBase_radicalPairing {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {n : ℕ} (N : Vec k n →ₗ[k] V) (onto : Function.Surjective N)
    (B : Mat k n) (size : finrank k (restrictedMatrixRadical B N.ker)=finrank k V)
    (transverse : N.ker ⊓ B.mulVecLin.ker=⊥) :
    ∃ E : restrictedMatrixRadical B N.ker ≃ₗ[k] Dual k V,
      ∀ r x,(E r) (N x)=x ⬝ᵥ B *ᵥ (r : Vec k n) := by
  let R := restrictedMatrixRadical B N.ker
  obtain ⟨S,sec⟩ := N.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let H := S.dualMap.comp ((dotProductEquiv k (Fin n)).toLinearMap.comp (B.mulVecLin.comp R.subtype))
  have formula (r : R) (x : Vec k n) : H r (N x)=x ⬝ᵥ B *ᵥ (r : Vec k n) := by
    have hx : x-S (N x) ∈ N.ker := by
      change N (x-S (N x))=0
      rw [map_sub,show N (S (N x))=N x from DFunLike.congr_fun sec _,sub_self]
    have vanish := ((mem_restrictedMatrixRadical B N.ker r).mp r.property).2 _ hx
    change (x-S (N x)) ⬝ᵥ B *ᵥ (r : Vec k n)=0 at vanish
    rw [sub_dotProduct,sub_eq_zero] at vanish
    exact (dotProduct_comm _ _).trans vanish.symm
  have injects : Function.Injective H := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro r h
    have killed : B *ᵥ (r : Vec k n)=0 := by
      apply dotProduct_eq_zero
      intro x
      rw [dotProduct_comm,←formula,h]
      rfl
    apply Subtype.ext
    exact (transverse ▸ (show (r : Vec k n) ∈ N.ker ⊓ B.mulVecLin.ker from
      ⟨((mem_restrictedMatrixRadical ..).mp r.property).1,killed⟩) : (r : Vec k n)∈(⊥ : Submodule k (Vec k n)))
  have dimension : finrank k R=finrank k (Dual k V) := by simpa [R] using size
  exact ⟨LinearEquiv.ofBijective H ⟨injects,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp injects⟩,formula⟩

end DimensionGrowth
