/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueSignedTower
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricCharacterSummand
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerOpenCut
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRanks
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions

/-! The two compact modules used by the shared ranks are inverse limits
of the residue-field coefficient diagrams after geometric pullback. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleLinearHom FourierConstructibleCurve EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients KummerSign BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
variable {v u : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k := k) (A.domain t) v)
    (U : ConstructiblePhaseModel (k := k) (A.domain t) u)
local notation "Ω" => Alg k
local notation "K₀" => parameterResidueField t
local notation "I₀" => residueClosureIdeal A t
local notation "Q₀" => Poly (K₀) n ⧸ I₀
local notation "Q₁" => fourierComponentRing (A.domain t)
local notation "π₀" => Ideal.Quotient.mk (I₀)
local notation "π₁" => Ideal.Quotient.mk (vanishingIdeal Ω (A.domain t))
local notation "φ" => residueClosureRingMap A t
local notation "Λ" => Integral k
local notation "base₀" => ((quotientPolynomialCoefficients (I₀)).comp (algebraMap k (K₀))).toAlgebra
local notation "base₁" R:arg => ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra

/-- On every chosen compactification all degrees and characters are obtained
from one cut diagram of sheaves on the arithmetic reduced closure. -/
def residueAdditiveDiagram (P : Poly (K₀) n) : ℕᵒᵖ ⥤ ModSheaf (Spec (.of (Q₀))) (Λ) := by
  let := phaseCoordinateRing_nontrivial M
  let : Nontrivial (Q₀) := (φ).domain_nontrivial
  let : Algebra k (Q₀) := base₀
  exact fourierIntegralLevelDiagram (k := k) ((π₀) P) ⋙ residueClosureSelector A t (Λ)

theorem residueAdditiveCompactModelOn (desc : A.definedOver) {b : ℕ} (cx : complexity (A.domain t) b)
    (P : Poly (K₀) n) (eqP : (φ) ((π₀) P) = M.phase) (odd : ringChar k ≠ 2) :
    ∀ C : TauCeti.Compactification (Spec.algebraMap Ω (Q₁)),
      ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ),
      Nonempty (M.compactModule odd ι ψ i ≅ (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
        (limit ((residueAdditiveDiagram A t M P) ⋙ arithmeticPullback (residueClosureProjection A t) (ModuleCat.{0} (Λ)) ⋙
          fourierCompactModuleFunctor C.j (Λ) i))) := by
  let := phaseCoordinateRing_nontrivial M
  let : Nontrivial (Q₀) := (φ).domain_nontrivial
  let : Algebra k (Q₁) := base₁ (Q₁)
  let : Algebra k (Q₀) := base₀
  let := finiteTypeSpecNoetherian Ω (Q₁)
  have base (c : k) : (φ) (algebraMap k (Q₀) c) = algebraMap k (Q₁) c := by
    change (φ) ((π₀) (MvPolynomial.C (algebraMap k (K₀) c))) = (π₁) (MvPolynomial.C (algebraMap k Ω c))
    rw [residueClosureRingMap_class,MvPolynomial.map_C]
    rfl
  let T := fourierIntegralLevelDiagram (k := k) ((π₀) P)
  refine fun C ι ψ i ↦
    ⟨M.compactModuleOnModel_of_curveBaseChange EndpointOrthogonality.properCurveBaseChange C odd ι ψ i ≪≫ ?_⟩
  let e := residueAdditiveCoefficientTower A t desc cx M base P eqP
  exact (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).mapIso
    (HasLimit.isoOfNatIso (Functor.isoWhiskerRight e.symm (fourierCompactModuleFunctor C.j (Λ) i)))

theorem residueAdditiveCompactModel (desc : A.definedOver) {b : ℕ} (cx : complexity (A.domain t) b)
    (P : Poly (K₀) n) (eqP : (φ) ((π₀) P) = M.phase) (odd : ringChar k ≠ 2) :
    ∃ D : ℕᵒᵖ ⥤ ModSheaf (Spec (.of (Q₀))) (Λ),
      ∀ C : TauCeti.Compactification (Spec.algebraMap Ω (Q₁)),
      ∀ (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ),
      Nonempty (M.compactModule odd ι ψ i ≅ (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
        (limit (D ⋙ arithmeticPullback (residueClosureProjection A t) (ModuleCat.{0} (Λ)) ⋙
          fourierCompactModuleFunctor C.j (Λ) i))) :=
  ⟨residueAdditiveDiagram A t M P, residueAdditiveCompactModelOn A t M desc cx P eqP odd⟩

variable (P Q : Poly (parameterResidueField t) n)
local notation "q₀" => (π₀) Q
local notation "B₀" => Localization.Away (q₀)
local notation "loc₀" => @algebraMap (Q₀) (B₀) (Ideal.Quotient.commSemiring (I₀)) inferInstance inferInstance
local notation "loc₁" => algebraMap (Q₁) U.unitChart

/-- The signed compact module on the actual quadratic unit chart is computed
by one arithmetic diagram on every compactification and in every degree. -/
def residueSignedDiagram (eqQ : (φ) ((π₀) Q) = U.phase)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain t, u x ≠ 0) :
    ℕᵒᵖ ⥤ ModSheaf (Spec (.of (B₀))) (Λ) := by
  let := U.unitChart_nontrivial nz
  let : Nontrivial (B₀) := (residualUnitMap A t U Q eqQ).domain_nontrivial
  let := ((loc₀).comp ((quotientPolynomialCoefficients (I₀)).comp (algebraMap k (K₀)))).toAlgebra
  have two : IsUnit (2 : B₀) := by
    simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k (B₀))
  let et := (cover_finiteEtale ((loc₀) (q₀)) (IsLocalization.Away.algebraMap_isUnit _) two).1
  exact signedTower (k := k) ((loc₀) ((π₀) P)) ((loc₀) (q₀)) et ⋙ residualUnitCut A t Q (Λ)

theorem residueSignedCompactModelOn (desc : A.definedOver) {b : ℕ} (cx : complexity (A.domain t) b)
    (eqP : (φ) ((π₀) P) = M.phase) (eqQ : (φ) ((π₀) Q) = U.phase)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain t, u x ≠ 0) :
    ∀ (C : TauCeti.Compactification (Spec.algebraMap Ω U.unitChart)) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ),
      Nonempty (M.signCompactModule U nz odd ι ψ i ≅ (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
        (limit ((residueSignedDiagram A t U P Q eqQ odd nz) ⋙ arithmeticPullback (Spec.map (CommRingCat.ofHom (residualUnitMap A t U Q eqQ))) (ModuleCat.{0} (Λ)) ⋙
          fourierCompactModuleFunctor C.j (Λ) i))) := by
  let := U.unitChart_nontrivial nz
  let : Nontrivial (B₀) := (residualUnitMap A t U Q eqQ).domain_nontrivial
  let := base₁ U.unitChart
  let := ((loc₀).comp ((quotientPolynomialCoefficients (I₀)).comp (algebraMap k (K₀)))).toAlgebra
  have two : IsUnit (2 : B₀) := by
    simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k (B₀))
  let et := (cover_finiteEtale ((loc₀) (q₀)) (IsLocalization.Away.algebraMap_isUnit _) two).1
  let T := signedTower (k := k) ((loc₀) ((π₀) P)) ((loc₀) (q₀)) et
  refine fun C ι ψ i ↦
    ⟨ConstructiblePhaseModel.signCompactOnModel (U := U) (P := M) nz odd C ι ψ i ≪≫ ?_⟩
  let e := residueSignedCoefficientTower A t M U P Q eqP eqQ desc cx odd nz et
  exact (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).mapIso
    (HasLimit.isoOfNatIso (Functor.isoWhiskerRight e.symm (fourierCompactModuleFunctor C.j (Λ) i)))

theorem residueSignedCompactModel (desc : A.definedOver) {b : ℕ} (cx : complexity (A.domain t) b)
    (eqP : (φ) ((π₀) P) = M.phase) (eqQ : (φ) ((π₀) Q) = U.phase)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain t, u x ≠ 0) :
    ∃ D : ℕᵒᵖ ⥤ ModSheaf (Spec (.of (B₀))) (Λ),
      ∀ (C : TauCeti.Compactification (Spec.algebraMap Ω U.unitChart)) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ),
      Nonempty (M.signCompactModule U nz odd ι ψ i ≅ (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
        (limit (D ⋙ arithmeticPullback (Spec.map (CommRingCat.ofHom (residualUnitMap A t U Q eqQ))) (ModuleCat.{0} (Λ)) ⋙
          fourierCompactModuleFunctor C.j (Λ) i))) :=
  ⟨residueSignedDiagram A t U P Q eqQ odd nz, residueSignedCompactModelOn A t M U P Q desc cx eqP eqQ odd nz⟩

end DimensionGrowth.Deligne
