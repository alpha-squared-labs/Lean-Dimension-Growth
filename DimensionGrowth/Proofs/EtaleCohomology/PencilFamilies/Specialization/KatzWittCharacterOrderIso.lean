/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterOrder
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-! Completeness of the integral character order identifies it with the
full Witt ring of the finite character residue field. -/

public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth.Katz
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem finiteModule_precomplete {R : Type} [CommRing R] (I : Ideal R) [IsPrecomplete I R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] : IsPrecomplete I M := by
  apply (AdicCompletion.of_surjective_iff (I := I) (M := M)).mp
  intro z
  obtain ⟨t,rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M z
  refine TensorProduct.inductionOn t (fun a x ↦ ?_) (fun t u ht hu ↦ ?_)
  · obtain ⟨r,rfl⟩ := AdicCompletion.of_surjective I R a
    refine ⟨r • x,?_⟩
    rw [map_smul,AdicCompletion.ofTensorProduct_tmul]
    exact (IsScalarTower.algebraMap_smul (AdicCompletion I R) r _).symm
  · obtain ⟨a,ha⟩ := ht
    obtain ⟨b,hb⟩ := hu
    exact ⟨a+b,by rw [map_add,map_add,ha,hb]⟩

namespace FiniteCharacterResidue
variable {k : Type} [Field k] [Fintype k] {ι : Coeff →+* ℂ} {ψ : AddChar k ℂ} (c : FiniteCharacterResidue ι ψ)
local notation "W" => WittVector 2 c.S
local notation "O" => ↥(characterOrder ι ψ)
local notation "twoIdeal" R:arg => Ideal.span ({(2:R)} : Set R)
local notation "π" => characterOrderMap ι ψ
local instance : Algebra ℤ_[2] (W) := (wittBinaryHom c.S).toAlgebra

/-- Every Witt coefficient comes from the original two-adic character order. -/
theorem wittOrderHom_surjective (odd : ringChar k ≠ 2) : Function.Surjective (c.wittOrderHom odd) := by
  let g := (c.wittOrderHom odd).toRingHom
  have im {A B : Type} [CommRing A] [CommRing B] (h : A →+* B) : (twoIdeal A).map h = twoIdeal B := by
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  have : IsPrecomplete (twoIdeal ℤ_[2]) ℤ_[2] := by
    change IsPrecomplete (Ideal.span {((2:ℕ):ℤ_[2])}) ℤ_[2]
    rw [← PadicInt.maximalIdeal_eq_span_p (p := 2)]
    infer_instance
  have src : IsPrecomplete (twoIdeal (O)) (O) := im (algebraMap ℤ_[2] (O)) ▸
    (IsPrecomplete.map_algebraMap_iff (I := twoIdeal ℤ_[2]) (S := O)).mpr (finiteModule_precomplete (twoIdeal ℤ_[2]) (O))
  have tgt : IsHausdorff ((twoIdeal (O)).map g) (W) := by
    rw [im]
    change IsHausdorff (Ideal.span {((2:ℕ):(W))}) (W)
    infer_instance
  apply surjective_of_mk_map_comp_surjective (I := twoIdeal (O)) g
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a,ha⟩ := c.onto (WittVector.constantCoeff x)
  refine ⟨(π) a,?_⟩
  change Ideal.Quotient.mk _ (g ((π) a)) = Ideal.Quotient.mk _ x
  apply Ideal.Quotient.eq.mpr
  rw [im]
  apply (WittVector.mem_span_p_iff_coeff_zero_eq_zero (p := 2) _).mpr
  change WittVector.constantCoeff (g ((π) a) - x) = 0
  rw [map_sub,sub_eq_zero]
  exact (c.wittOrderHom_residue odd a).trans ha

/-- The coefficient identification respects the original binary scalars. -/
def wittOrderEquiv (odd : ringChar k ≠ 2) : (O) ≃ₐ[ℤ_[2]] (W) :=
  AlgEquiv.ofBijective (c.wittOrderHom odd) ⟨c.wittOrderHom_injective odd,c.wittOrderHom_surjective odd⟩

theorem wittOrderEquiv_value (odd : ringChar k ≠ 2) (a : k) :
    c.wittOrderEquiv odd ((π) (universal k ℤ_[2] a)) = WittVector.teichmuller 2 (c.character a) :=
  c.wittOrderHom_value odd a

end FiniteCharacterResidue
end DimensionGrowth.Katz
