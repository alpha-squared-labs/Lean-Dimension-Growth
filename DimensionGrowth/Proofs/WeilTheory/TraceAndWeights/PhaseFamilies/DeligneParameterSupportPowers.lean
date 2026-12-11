/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialExtensionTrace
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueCanonicalRoots

/-! All normalized extension traces of the common residue-field Frobenius
on the original polynomial coefficient tower and its canonical support cut. -/
public noncomputable section
open MvPolynomial Topology AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    {m n : ℕ} (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "Ω" => Alg k
local notation "t" => extendVec j.toRingHom z
local notation "L" => ↥(parameterResidueField (t))
local notation "I" => residueClosureIdeal A (t)

local notation "Λ" => Integral k
variable (U : ConstructiblePhaseModel (k := k) (A.domain (extendVec j.toRingHom z)) (A.unit (extendVec j.toRingHom z))) (P Q : Poly (parameterResidueField (extendVec j.toRingHom z)) n)
    (eqQ : residueClosureRingMap A (extendVec j.toRingHom z) (Ideal.Quotient.mk (residueClosureIdeal A (extendVec j.toRingHom z)) Q) = U.phase)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain (extendVec j.toRingHom z), A.unit (extendVec j.toRingHom z) x ≠ 0)
local notation "R" => Localization.Away (Ideal.Quotient.mk (I) Q)
local instance parameterSupportUnitAlgebra : Algebra (L) (R) := coordinateUnitAlgebra (I) Q
variable (J : CompactificationOf (Over.mk (Spec.algebraMap (parameterResidueField (extendVec j.toRingHom z))
    (Localization.Away (Ideal.Quotient.mk (residueClosureIdeal A (extendVec j.toRingHom z)) Q)))))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (p a : ℕ) [Fact p.Prime] [CharP (parameterResidueField (extendVec j.toRingHom z)) p] (card : Fintype.card (parameterResidueField (extendVec j.toRingHom z)) = p^a) (hp : 2≠p)
local notation "rows" => canonicalSupportRows (L) (A.domain (t)) (n+1)
local notation "rs" => residueCanonicalRoots A (t) U P Q eqQ odd nz J ι ψ p a card

include hp in
theorem parameterSupportTree_extensionTrace :
    letI := (parameterFieldEmbedding j z).toRingHom.toAlgebra
    alternatingRootPowers n (parameterExtensionDegree j z) (rs) =
      polynomialRowsProjectedCount j P Q ψ (I) (rows) := by
  let := (parameterFieldEmbedding j z).toRingHom.toAlgebra
  have : IsScalarTower k (L) E := IsScalarTower.of_algebraMap_eq' (parameterFieldEmbedding j z).comp_algebraMap.symm
  let := j.toRingHom.toAlgebra
  have : IsScalarTower (L) E Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ (parameterFieldEmbedding_commutes j z x).symm)
  have : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ (j.commutes x).symm)
  have : IsAlgClosure (L) Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) (L)⟩
  have : IsAlgClosure E Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) E⟩
  have ch : ringChar E = p := (Algebra.ringChar_eq (L) E).symm.trans (ringChar.eq (L) p)
  have : CharP E p := by rw [← ch]; exact ringChar.charP E
  have : NeZero (2:E) := ⟨Ring.two_ne_zero ((ringChar.eq E p) ▸ hp.symm)⟩
  have : NeZero (2:L) := ⟨Ring.two_ne_zero ((ringChar.eq (L) p) ▸ hp.symm)⟩
  let := U.unitChart_nontrivial nz
  let : Nontrivial (R) := (residualUnitMap A (t) U Q eqQ).domain_nontrivial
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (parameterExtensionDegree_pos j z).ne'
  have q' : Fintype.card E = p^(a*(d+1)) := (parameterResidue_card_pow j z).symm.trans (by rw [card,hd,Nat.pow_mul])
  rw [hd]
  unfold residueCanonicalRoots
  rw [residueSignedDiagram_eq_rows]
  exact polynomialSupportTree_extensionTrace P Q ι ψ odd p a card hp (IsAlgClosure.equiv (L) (Alg (L)) Ω)
    (IsAlgClosure.equiv E (Alg E) Ω) j d q' (rows) (I) _ rfl J

end DimensionGrowth.Deligne
