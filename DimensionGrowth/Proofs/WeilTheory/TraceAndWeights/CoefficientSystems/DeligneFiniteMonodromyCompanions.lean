/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierTwistCharacter
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DeligneConjectureConclusions
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-! Number-field models and finite-place companions for finite monodromy in the
weight theorem of Stacks 03VH. -/

@[expose] public noncomputable section
open Polynomial Matrix
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
variable {G P : Type*} {H K : Type} [Group G] [TopologicalSpace G] [Group H] [Fintype H]
  [TopologicalSpace H] [DiscreteTopology H] [Field K] [CharZero K]

/-- A representation obtained from a finite quotient and a number field supplies
all three pointwise arithmetic inputs of Stacks 03VH, including its companions. -/
theorem finiteQuotient_deligneConclusions (E : IntermediateField ℚ K) [NumberField E]
    {r : ℕ} (π : G →* H) (hπ : Continuous π) (σ : H →* GL (Fin r) E)
    (Fr : P → G) (p : ℕ) (ι : K →+* ℂ) :
    HasDeligneConclusions Fr p ι (((GeneralLinearGroup.map (algebraMap E K)).comp σ).comp π) := by
  let Q (x : P) := (σ (π (Fr x))).val.charpoly
  have equivPoly {L : Type} [Field L] (φ : E →+* L) (h : H) :
      ((GeneralLinearGroup.map φ (σ h)).val).charpoly = (σ h).val.charpoly.map φ :=
    Matrix.charpoly_map _ _
  constructor
  · refine ⟨E,inferInstance,fun x n ↦ ?_⟩
    change ((GeneralLinearGroup.map _ (σ (π (Fr x)))).val.charpoly).coeff n ∈ E
    rw [equivPoly, Polynomial.coeff_map]
    exact ((Q x).coeff n).property
  · intro x z hz
    let h := π (Fr x)
    let φ := ι.comp (algebraMap E K)
    let T := (GeneralLinearGroup.map φ).comp σ
    have root : (T h).val.charpoly.IsRoot z := by
      change (((GeneralLinearGroup.map _ (σ h)).val.charpoly).map ι).IsRoot z at hz
      rwa [equivPoly, Polynomial.map_map, ← equivPoly] at hz
    let n := Fintype.card H
    have ht : (T h).val ^ n = 1 := by
      have e : T h ^ n = 1 := (map_pow T h n).symm.trans ((congrArg T (pow_card_eq_one (x := h))).trans T.map_one)
      exact congrArg Units.val e
    have eig := (Module.End.hasEigenvalue_iff_isRoot_charpoly (T h).val.mulVecLin z).mpr
      (by rw [Matrix.charpoly_mulVecLin]; exact root)
    obtain ⟨v,hv⟩ := eig.exists_hasEigenvector
    have pow := hv.pow_apply n
    rw [← Matrix.mulVecLin_pow, ht, Matrix.mulVecLin_one] at pow
    apply Complex.norm_eq_one_of_pow_eq_one _ (Fintype.card_ne_zero (α := H))
    exact (smul_left_injective ℂ hv.2) (pow.symm.trans (one_smul ℂ v).symm)
  · refine ⟨E,inferInstance,Q,fun x ↦ (equivPoly _ _).symm,fun v _ ↦ ?_⟩
    let σv := (GeneralLinearGroup.map (algebraMap E (v.adicCompletion E))).comp σ
    exact ⟨σv.comp π, (continuous_of_discreteTopology (f := σv)).comp hπ, fun x ↦ equivPoly _ _⟩

/-- In rank one the character values generate a number field because all of
them are roots of unity. This supplies the number-field model for a finite
character, including an additive character written on the multiplicative alias. -/
theorem finiteCharacter_deligneConclusions (π : G →* H) (hπ : Continuous π) (χ : H →* K)
    (Fr : P → G) (p : ℕ) (ι : K →+* ℂ) :
    HasDeligneConclusions Fr p ι (((GeneralLinearGroup.scalar (Fin 1)).comp χ.toHomUnits).comp π) := by
  let E := IntermediateField.adjoin ℚ (Set.range χ)
  have member (h : H) : χ h ∈ E := IntermediateField.subset_adjoin ℚ _ ⟨h,rfl⟩
  have : FiniteDimensional ℚ E := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨h,rfl⟩
    have tor : (χ h) ^ Fintype.card H = 1 :=
      (χ.map_pow _ _).symm.trans ((congrArg χ (pow_card_eq_one (x := h))).trans χ.map_one)
    exact ⟨Polynomial.X ^ Fintype.card H - 1, Polynomial.monic_X_pow_sub_one Fintype.card_ne_zero,
      by simp [tor]⟩
  have : NumberField E := {}
  let χE : H →* E := χ.codRestrict E member
  let σ := (GeneralLinearGroup.scalar (Fin 1)).comp χE.toHomUnits
  have eq : (GeneralLinearGroup.map (algebraMap E K)).comp σ =
      (GeneralLinearGroup.scalar (Fin 1)).comp χ.toHomUnits := by
    apply MonoidHom.ext
    intro h
    exact GeneralLinearGroup.map_scalar (algebraMap E K) _
  rw [← eq]
  exact finiteQuotient_deligneConclusions E π hπ σ Fr p ι

end DimensionGrowth.Deligne

namespace DimensionGrowth.ArtinSchreierTwist
variable {k F Ω K P : Type} [Field k] [Fintype k] [Field F] [Field Ω]
  [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [Algebra.IsAlgebraic F Ω]
  [Field K] [CharZero K]
/-- The Galois character of the Artin–Schreier equation uses the inverse
translation. Its evaluation on geometric Frobenius is the additive character
of the field trace, as in `geometricFrobenius_value`. -/
theorem character_deligneConclusions (ψ : AddChar k K) {u : Ω} {r : F}
    (root : u ^ Fintype.card k - u = algebraMap F Ω r) (Fr : P → (Ω ≃ₐ[F] Ω)) (p : ℕ)
    (ι : K →+* ℂ) :
    HasDeligneConclusions Fr p ι ((GeneralLinearGroup.scalar (Fin 1)).comp (character ψ root)) := by
  let : TopologicalSpace (Multiplicative k) := ⊥
  let : DiscreteTopology (Multiplicative k) := ⟨rfl⟩
  let χ := ψ.toMonoidHom.comp (invMonoidHom : Multiplicative k →* Multiplicative k)
  have cont : Continuous (translation root) :=
    (translation root).continuous_of_isOpen_ker (translation_openKernel root)
  have eq : ((GeneralLinearGroup.scalar (Fin 1)).comp χ.toHomUnits).comp (translation root) =
      (GeneralLinearGroup.scalar (Fin 1)).comp (character ψ root) := by
    apply MonoidHom.ext
    intro g
    apply congrArg (GeneralLinearGroup.scalar (Fin 1))
    exact (map_inv ψ.toMonoidHom.toHomUnits (translation root g))
  rw [← eq]
  exact Deligne.finiteCharacter_deligneConclusions (translation root) cont χ Fr p ι
end DimensionGrowth.ArtinSchreierTwist
