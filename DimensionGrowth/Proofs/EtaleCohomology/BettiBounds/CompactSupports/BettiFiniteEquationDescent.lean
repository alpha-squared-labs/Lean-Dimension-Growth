/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSaturation
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSaturation
public import DimensionGrowth.FiniteField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Descent of a bounded affine presentation over the algebraic closure
of a finite field. The finite extension may depend on the coefficients.
Base change recovers the unreduced equation scheme and every coordinate. -/
@[expose] public noncomputable section
open MvPolynomial Algebra.TensorProduct
open scoped TensorProduct Classical
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev equationIdeal {K : Type} [Field K] {m : ℕ} (F : Finset (Poly K m)) :=
  Ideal.span (F : Set (Poly K m))

abbrev equationRing {K : Type} [Field K] {m : ℕ} (F : Finset (Poly K m)) :=
  Poly K m ⧸ equationIdeal F

/-- All equations descend to the same finite extension, with the same
number of distinct equations and the original total-degree bound. -/
theorem finiteFieldOfEquations {k : Type} [Field k] [Finite k] {m : ℕ} (F : Finset (Poly (Alg k) m))
    {d : ℕ} (bound : ∀ p ∈ F, p.totalDegree ≤ d) :
    ∃ L : IntermediateField k (Alg k), FiniteDimensional k L ∧ Finite L ∧
      ∃ E : Finset (Poly L m), E.image (MvPolynomial.map (algebraMap L (Alg k))) = F ∧
        E.card = F.card ∧ ∀ p ∈ E, p.totalDegree ≤ d := by
  classical
  let cs := F.biUnion (fun p ↦ p.coeffs)
  let L := IntermediateField.adjoin k (cs : Set (Alg k))
  let : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin (fun x _ ↦ Algebra.IsIntegral.isIntegral (R := k) x)
  let φ := MvPolynomial.map (σ := Fin m) (algebraMap L (Alg k))
  have lift (p : F) : ∃ q, φ q = p.val := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    have h : c ∈ L := IntermediateField.subset_adjoin k _ (Finset.mem_biUnion.mpr ⟨p.val,p.property,hc⟩)
    exact ⟨⟨c,h⟩,rfl⟩
  choose pre eq using lift
  let E := F.attach.image pre
  have back : E.image φ = F := by
    ext p
    constructor
    · intro h
      obtain ⟨_,hq,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
      exact eq a ▸ a.property
    · intro hp
      let a : F := ⟨p,hp⟩
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨a,Finset.mem_attach ..,rfl⟩,eq a⟩
  have inj : Function.Injective φ := MvPolynomial.map_injective _ (algebraMap L (Alg k)).injective
  refine ⟨L,inferInstance,Finite.of_equiv _ (Module.finBasis k L).equivFun.toEquiv.symm,E,back,back ▸ (Finset.card_image_of_injective E inj).symm,?_⟩
  intro p hp
  have mem : φ p ∈ F := back ▸ Finset.mem_image_of_mem φ hp
  have deg : (φ p).totalDegree = p.totalDegree := by
    unfold totalDegree
    rw [show (φ p).support = p.support from support_map_of_injective p (algebraMap L (Alg k)).injective]
  exact deg ▸ bound _ mem

variable {L K : Type} [Field L] [Field K] [Algebra L K] {m : ℕ}
variable (E : Finset (Poly L m)) (F : Finset (Poly K m))
variable (eq : E.image (MvPolynomial.map (algebraMap L K)) = F)

include eq in
private theorem equationIdeal_map :
    (equationIdeal E).map (MvPolynomial.map (algebraMap L K)) = equationIdeal F := by
  rw [← eq,equationIdeal,Ideal.map_span]
  simp [equationIdeal]

/-- Base extension recovers the equation quotient itself, including
possible nilpotents in the given presentation. -/
@[no_expose] def equationRingBaseChange : K ⊗[L] equationRing E ≃ₐ[K] equationRing F :=
  (polyQuotientFibre (equationIdeal E) K).trans
    (Ideal.quotientEquivAlgOfEq K (equationIdeal_map E F eq))

theorem equationRingBaseChange_mk (p : Poly L m) :
    equationRingBaseChange E F eq (1 ⊗ₜ[L] Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (equationIdeal F) (MvPolynomial.map (algebraMap L K) p) := by
  rw [equationRingBaseChange,AlgEquiv.trans_apply,polyQuotientFibre_class]
  rfl

theorem equationRingBaseChange_coordinate (i : Fin m) :
    equationRingBaseChange E F eq (1 ⊗ₜ[L] Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk (equationIdeal F) (X i) := by
  rw [equationRingBaseChange_mk,map_X]

end DimensionGrowth.BettiPhaseGraph
