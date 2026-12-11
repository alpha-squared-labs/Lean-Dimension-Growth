/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneParameterFieldPresentation

/-! Equations defined over the residue field of a geometric parameter can be
written as polynomial families over the base. The same family specializes in
every finite extension presenting the parameter. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne

variable {k : Type} [Field k] {m n : ℕ}

/-- The coordinates of an algebraic parameter generate its residue field as an
algebra, so lifting a coefficient introduces no denominators. -/
theorem exists_parameterPolynomial (t : Vec (Alg k) m) (c : parameterResidueField t) :
    ∃ Q : Poly k m, aeval t Q = c.val := by
  have mem : c.val ∈ (IntermediateField.adjoin k (Set.range t)).toSubalgebra := c.property
  rw [IntermediateField.adjoin_toSubalgebra, ← MvPolynomial.aeval_range] at mem
  exact mem

/-- A polynomial over the residue field is the specialization of one polynomial
over the original base in the parameter and fibre coordinates. -/
theorem exists_parameterFamilyPolynomial (t : Vec (Alg k) m) (P : Poly (parameterResidueField t) n) :
    ∃ Q : Poly k (m+n), ∀ x : Vec (Alg k) n, aeval (Fin.append t x) Q =
      eval₂Hom (parameterResidueField t).val.toRingHom x P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨q,hq⟩ := exists_parameterPolynomial t c
    refine ⟨rename (Fin.castAdd n) q,fun x ↦ ?_⟩
    rw [aeval_rename, eval₂Hom_C]
    have eq : Fin.append t x ∘ Fin.castAdd n = t := funext fun i ↦ Fin.append_left ..
    rw [eq]
    exact hq
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,fun x ↦ by rw [map_add, map_add, hP, hQ]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp
    exact ⟨P * X (i.natAdd m),fun x ↦ by rw [map_mul,map_mul,hP,aeval_X,Fin.append_right,eval₂Hom_X']⟩

/-- The lift works in every presentation of the parameter over an extension
field through the fixed residue-field embedding. -/
theorem parameterFamilyPolynomial_eval_extension {E : Type} [Field E] [Algebra k E]
    (j : E →ₐ[k] Alg k) (z : Vec E m) (x : Vec E n)
    (P : Poly (parameterResidueField (extendVec j.toRingHom z)) n) (Q : Poly k (m+n))
    (lift : ∀ y : Vec (Alg k) n, aeval (Fin.append (extendVec j.toRingHom z) y) Q =
      eval₂Hom (parameterResidueField (extendVec j.toRingHom z)).val.toRingHom y P) :
    aeval (Fin.append z x) Q = eval₂Hom (parameterFieldEmbedding j z).toRingHom x P := by
  apply j.injective
  change j (aeval (Fin.append z x) Q) = j.toRingHom (eval₂Hom _ _ P)
  rw [MvPolynomial.comp_aeval_apply (Fin.append z x) j Q, MvPolynomial.map_eval₂Hom _ _ j.toRingHom]
  have comp : j.toRingHom.comp (parameterFieldEmbedding j z).toRingHom =
      (parameterResidueField (extendVec j.toRingHom z)).val.toRingHom :=
    RingHom.ext (parameterFieldEmbedding_commutes j z)
  rw [comp]
  have coordinates : (fun i ↦ j (Fin.append z x i)) =
      Fin.append (extendVec j.toRingHom z) (extendVec j.toRingHom x) := by
    funext i
    cases i using Fin.addCases <;> simp [extendVec]
  rw [coordinates]
  exact lift _

end DimensionGrowth.Deligne
