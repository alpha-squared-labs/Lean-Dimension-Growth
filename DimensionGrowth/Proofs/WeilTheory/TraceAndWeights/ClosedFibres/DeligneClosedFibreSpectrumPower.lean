/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitChartSpectrum
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedFibreSpectra

/-! Residue-field invariance of the weights of the signed arithmetic cohomology of
the actual polynomial presentation chosen at a geometrically closed phase fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial
open scoped Classical
namespace DimensionGrowth.Deligne
open EllipticHalving EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 600000

private abbrev quotientCoefficientAlgebra (L : Type) [Field L] {n : ℕ} (I : Ideal (Poly L n)) :
    Algebra L (Poly L n ⧸ I) := inferInstance

private theorem polynomialChartScalarExtension_scalars {k F E : Type} [Field k] [Field F] [Field E]
    [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E] {n : ℕ} (I : Ideal (Poly F n)) (x : k) :
    baseChartRingMap (polynomialChartScalarExtension (E := E) I) (algebraMap k (Poly F n ⧸ I) x) =
      algebraMap k (Poly E n ⧸ I.map (MvPolynomial.map (σ := Fin n) (algebraMap F E))) x := by
  rw [IsScalarTower.algebraMap_apply k F (Poly F n ⧸ I),baseChartRingMap_algebraMap,
    ← IsScalarTower.algebraMap_apply k F E, ← IsScalarTower.algebraMap_apply k E _]

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
    (ι : Coeff →+* ℂ)
local notation "t" => extendVec j.toRingHom z
local notation "F" => parameterResidueField (t)
local notation "z₀" => residueParameter (t)
local notation "ι₀" => ι.comp (algebraMap ℚ_[2] Coeff)
variable (odd : ringChar k ≠ 2) (size : ∃ b, A.bounded b)
    (pt : (A.domain (extendVec j.toRingHom z)).Nonempty)
    (closed : zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain (extendVec j.toRingHom z))) = A.domain (extendVec j.toRingHom z))
local notation "C" => residueFibrePresentation A (t) desc size.choose_spec closed
local notation "C'" => ClosedFibrePresentation.extendResidue j z A (C)

include pt closed in
/-- The powers of the residue characteristic used to define arithmetic Frobenius
are unique, so its stored exponent can be expressed in a common characteristic. -/
theorem closedArithmeticFibreOperators_eq_presentation (p a : ℕ) [Fact p.Prime] [CharP E p]
    (q : Fintype.card E = p^a) (hp : 2 ≠ p) :
    closedArithmeticFibreOperators j A desc z ι odd size pt closed =
      ClosedFibrePresentation.arithmeticOperators j A desc z ι (C') size.choose_spec pt p a q hp := by
  have prime_eq : ringChar E = p := ringChar.eq E p
  subst p
  let card := FiniteField.card E (ringChar E)
  have ha : (card.choose : ℕ) = a := Nat.pow_right_injective (Fact.out : (ringChar E).Prime).two_le
    (card.choose_spec.2.symm.trans q)
  subst a
  rfl

variable (P : ClosedFibrePresentation (parameterResidueField (extendVec j.toRingHom z)).val A (residueParameter (extendVec j.toRingHom z))) {b : ℕ} (bound : A.bounded b)
    (p a : ℕ) [Fact p.Prime] [CharP (parameterResidueField (extendVec j.toRingHom z)) p] [CharP E p] (q : Fintype.card (parameterResidueField (extendVec j.toRingHom z)) = p^a)
    (d : ℕ) (q' : Fintype.card E = p^(a*(d+1))) (hp : 2 ≠ p)

include pt in
theorem ClosedFibrePresentation.signedSpectrum_extendResidue (ψ : AddChar k ℂ) (i : ℕ) :
    ((ClosedFibrePresentation.arithmeticOperators j A desc z ι (ClosedFibrePresentation.extendResidue j z A P) bound pt p (a*(d+1)) q' hp).operators).signedSpectrum ψ i =
      ((ClosedFibrePresentation.arithmeticOperators (F).val A desc (z₀) ι P bound pt p a q hp).operators.signedSpectrum ψ i).map (· ^ (d+1)) := by
  let := (parameterFieldEmbedding j z).toRingHom.toAlgebra
  have : IsScalarTower k (F) E := IsScalarTower.of_algebraMap_eq' (parameterFieldEmbedding j z).comp_algebraMap.symm
  let := j.toRingHom.toAlgebra
  have : IsScalarTower (F) E (Alg k) := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x ↦ (parameterFieldEmbedding_commutes j z x).symm)
  have : IsAlgClosure (F) (Alg k) :=
    ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Alg k) (F)⟩
  have : IsScalarTower k E (Alg k) := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x ↦ (j.commutes x).symm)
  have : IsAlgClosure E (Alg k) := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Alg k) E⟩
  have : NeZero (2 : F) := ⟨Ring.two_ne_zero ((ringChar.eq (F) p) ▸ hp.symm)⟩
  have : NeZero (2 : E) := ⟨Ring.two_ne_zero ((ringChar.eq E p) ▸ hp.symm)⟩
  let I := P.equations
  let φ := MvPolynomial.map (σ := Fin n) (algebraMap (F) E)
  let R := Poly (F) n ⧸ I
  let S := Poly E n ⧸ I.map φ
  let : Algebra (F) R := quotientCoefficientAlgebra (F) I
  let : Algebra E S := quotientCoefficientAlgebra E (I.map φ)
  let e := polynomialChartScalarExtension (E := E) I
  let P' := ClosedFibrePresentation.extendResidue j z A P
  have src := closedFibre_unitData (F).val A (z₀) I P.phase P.unit bound pt P.locus P.values
  have trg := closedFibre_unitData j A z P'.equations P'.phase P'.unit bound pt P'.locus P'.values
  have : Nontrivial R := src.1
  have : Nontrivial S := trg.1
  exact affineUnitDeckOperators_signedSpectrum_fieldExtension e
    (Ideal.Quotient.mk I P.phase) (Ideal.Quotient.mk I P.unit)
    (Ideal.Quotient.mk (I.map φ) (φ P.phase)) (Ideal.Quotient.mk (I.map φ) (φ P.unit))
    (polynomialChartScalarExtension_class I P.phase) (polynomialChartScalarExtension_class I P.unit)
    (polynomialChartScalarExtension_scalars (k := k) (E := E) I) src.2 trg.2 (IsAlgClosure.equiv (F) (Alg (F)) (Alg k)) (IsAlgClosure.equiv E (Alg E) (Alg k))
    p a q d q' hp (ι₀) ψ i

/-- Pulling the chosen presentation to the coordinate field itself gives its
original ideal and both original functions, including any nilpotents. -/
theorem ClosedFibrePresentation.extendResidue_self {K : Type} [Field K] [Fintype K] {m n : ℕ}
    (B : Phase K m n) (t₀ : Vec (Alg K) m)
    (P : ClosedFibrePresentation (parameterResidueField t₀).val B (residueParameter t₀)) :
    ClosedFibrePresentation.extendResidue (parameterResidueField t₀).val (residueParameter t₀) B P = P := by
  let L := parameterResidueField t₀
  have h : (parameterFieldEmbedding L.val (residueParameter t₀)).toRingHom = RingHom.id L := by
    apply RingHom.ext
    intro x
    apply L.val.injective
    exact parameterFieldEmbedding_commutes L.val (residueParameter t₀) x
  have e : MvPolynomial.map (σ := Fin n) (parameterFieldEmbedding L.val (residueParameter t₀)).toRingHom =
      RingHom.id (Poly L n) := by rw [h]; exact RingHom.ext MvPolynomial.map_id
  have ext (U V : ClosedFibrePresentation L.val B (residueParameter t₀))
      (hi : U.equations = V.equations) (hf : U.phase = V.phase) (hg : U.unit = V.unit) : U = V := by
    cases U; cases V; cases hi; cases hf; cases hg; rfl
  apply ext
  · change P.equations.map _ = P.equations
    rw [e,Ideal.map_id]
  · exact DFunLike.congr_fun e P.phase
  · exact DFunLike.congr_fun e P.unit

include pt closed in
/-- On the arithmetic models installed in the common realization, scalar extension
raises every signed eigenvalue to the degree of the parameter extension. -/
theorem closedArithmeticFibreOperators_signedSpectrum_power (ψ : AddChar k ℂ) (i : ℕ) :
    (closedArithmeticFibreOperators j A desc z ι odd size pt closed).operators.signedSpectrum ψ i =
      ((closedArithmeticFibreOperators (F).val A desc (z₀) ι odd size pt closed).operators.signedSpectrum ψ i).map
        (· ^ parameterExtensionDegree j z) := by
  let p := ringChar k
  have : CharP (F) p := (Algebra.charP_iff k (F) p).mp inferInstance
  have : CharP E p := (Algebra.charP_iff k E p).mp inferInstance
  let card := FiniteField.card (F) p
  have : Fact p.Prime := ⟨card.choose_spec.1⟩
  let a : ℕ := card.choose
  have q : Fintype.card (F) = p^a := card.choose_spec.2
  obtain ⟨d,degree⟩ := Nat.exists_eq_succ_of_ne_zero (parameterExtensionDegree_pos j z).ne'
  have degree' : parameterExtensionDegree j z = d+1 := degree
  have q' : Fintype.card E = p^(a*(d+1)) := by
    rw [pow_mul, ← q, ← degree', parameterResidue_card_pow j z]
  rw [closedArithmeticFibreOperators_eq_presentation j A desc z ι odd size pt closed p (a*(d+1)) q' odd.symm,
    closedArithmeticFibreOperators_eq_presentation (F).val A desc (z₀) ι odd size pt closed p a q odd.symm]
  change ((ClosedFibrePresentation.arithmeticOperators j A desc z ι (C') size.choose_spec pt p (a*(d+1)) q' odd.symm).operators).signedSpectrum ψ i =
    ((ClosedFibrePresentation.arithmeticOperators (F).val A desc (z₀) ι (ClosedFibrePresentation.extendResidue (F).val (z₀) A (C)) size.choose_spec pt p a q odd.symm).operators.signedSpectrum ψ i).map _
  rw [ClosedFibrePresentation.extendResidue_self,degree]
  exact ClosedFibrePresentation.signedSpectrum_extendResidue j A desc z ι pt (C) size.choose_spec
    p a q d q' odd.symm ψ i

include pt closed in
/-- The normalized weight multiset in each degree is already defined at the
coordinate field, for every bounded nonempty closed fibre in odd characteristic. -/
theorem arithmeticFibreWeights_eq_residue (ψ : AddChar k ℂ) (i : ℕ) :
    arithmeticFibreWeights j A desc z ι odd size pt closed ψ i = residueFibreWeights A desc ι odd size ψ i (t) pt closed :=
  arithmeticFibreWeights_of_power j A desc z ι odd size pt closed ψ i
    (closedArithmeticFibreOperators_signedSpectrum_power j A desc z ι odd size pt closed ψ i)


section Realization
variable (seed : EtaleData) (ι : Coeff →+* ℂ)
local notation "data₀" => withClosedFibreSpectra seed ι
local notation "data₁" => withFinitePhaseSpectra (withAffineFibreSpectra (data₀))
local notation "H" => ((data₁).withBettiGraphRanks ι).withGeometricRanks ι

/-- After descent of all weights, an infinite closed fibre only requires its
geometric rank comparison at the coordinate field. Nonclosed fibres require
the joint model of the character space with trace, rank and weights. -/
def RemainingClosedRanksAndNonclosedRealizations : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (A : Phase k m n) (ψ : AddChar k ℂ),
    ∀ (odd : ringChar k ≠ 2) (desc : A.definedOver) (size : ∃ b, A.bounded b), ψ ≠ 1 →
    ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (j : E →ₐ[k] Alg k) (z : Vec E m) (inf : (A.domain (extendVec j.toRingHom z)).Infinite),
      ¬ UnitAffineFibre A (extendVec j.toRingHom z) →
      let t₀ := extendVec j.toRingHom z
      if closed : zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain t₀)) = A.domain t₀ then
        ∀ i, (H).rank A ψ t₀ i = (residueFibreWeights A desc ι odd size ψ i t₀ inf.nonempty closed).card
      else Nonempty (PhaseDeckRealization j A desc z ι ψ (H))

theorem traceAndWeights_of_closedRanksAndNonclosedRealizations
    (h : RemainingClosedRanksAndNonclosedRealizations seed ι) : Claim.traceAndWeights (H) := by
  apply traceAndWeights_of_residueFieldComparisons seed ι
  intro k _ _ m n A ψ odd desc size nt E _ _ _ _ j z inf nonaff
  have hh := h k m n A ψ odd desc size nt E j z inf nonaff
  dsimp only at hh ⊢
  split at hh
  next closed =>
    rw [dite_eq_left closed]
    exact fun i ↦ ⟨hh i,arithmeticFibreWeights_eq_residue j A desc z ι odd size inf.nonempty closed ψ i⟩
  next nc => simpa only [dite_eq_right nc] using hh

end Realization
end DimensionGrowth.Deligne
