/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueCompactModels
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueChart
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneTwistGeometricCompact
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions

/-! Scalar extension of the arithmetic support charts is the geometric chart
itself. Its map into the base change of an arithmetic compactification is
therefore the open immersion in the compact Frobenius comparison. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.Frobenius
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open EllipticHalving
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Charts
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
    (desc : A.definedOver)
local notation "Ω" => Alg k
local notation "F₀" => ↥(parameterResidueField t)
local notation "I₀" => residueClosureIdeal A t
local notation "I₁" => vanishingIdeal Ω (A.domain t)
local notation "Q₀" => Poly (F₀) n ⧸ I₀
local notation "Q₁" => fourierComponentRing (A.domain t)

abbrev coordinateQuotientAlgebra {F : Type} [Field F] {d : ℕ} (J : Ideal (Poly F d)) :
    Algebra F (Poly F d ⧸ J) := inferInstance

abbrev coordinateUnitAlgebra {F : Type} [Field F] {d : ℕ} (J : Ideal (Poly F d)) (g : Poly F d) :
    Algebra F (Localization.Away (Ideal.Quotient.mk J g)) := inferInstance

local instance : Algebra (F₀) (Q₀) := coordinateQuotientAlgebra (I₀)
local instance : Algebra Ω (Q₁) := coordinateQuotientAlgebra (I₁)

def polynomialClosureScalarEquiv {F K : Type} [Field F] [Field K] [Algebra F K] {d : ℕ}
    (J : Ideal (Poly F d)) (N : Ideal (Poly K d))
    (eqs : J.map (MvPolynomial.map (algebraMap F K)) = N) :=
  (polynomialChartScalarExtension (E := K) J).trans (Ideal.quotientEquivAlgOfEq K eqs)

def residueClosureScalarEquiv :=
  @polynomialClosureScalarEquiv (F₀) Ω _ _ _ n (I₀) (I₁) (residueClosureIdeal_map A t desc)

theorem residueClosureScalarEquiv_map : baseChartRingMap (R := (F₀)) (S := Ω) (A := (Q₀)) (A' := (Q₁)) (residueClosureScalarEquiv A t desc) = residueClosureRingMap A t := by
  apply RingHom.ext
  intro r
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact (polynomialReduced_closureClass (I₀) (I₁) (residueClosureIdeal_map A t desc) P).trans
    (residueClosureRingMap_class A t P).symm

variable {u : Vec (Alg k) n → Alg k} (U : ConstructiblePhaseModel (k := k) (A.domain t) u)
    (Q : Poly (parameterResidueField t) n)
    (eqQ : residueClosureRingMap A t (Ideal.Quotient.mk (residueClosureIdeal A t) Q) = U.phase)
local notation "q" => Ideal.Quotient.mk (I₀) Q
local notation "B₀" => Localization.Away (q)

local instance : Algebra (F₀) (B₀) := coordinateUnitAlgebra (I₀) Q

def residualUnitScalarEquiv :=
  principalChartScalarExtension (residueClosureScalarEquiv A t desc) (q) U.phase
    (by rw [residueClosureScalarEquiv_map]; exact eqQ)

theorem residualUnitScalarEquiv_map :
    baseChartRingMap (R := (F₀)) (S := Ω) (A := (B₀)) (A' := U.unitChart) (residualUnitScalarEquiv A t desc U Q eqQ) = residualUnitMap A t U Q eqQ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (q))
  apply RingHom.ext
  intro r
  exact (principalChartScalarExtension_class _ _ _ _ r).trans (by
    rw [residueClosureScalarEquiv_map]
    exact (residualUnitMap_class A t U Q eqQ r).symm)

end Charts

section Compactifications
variable {F K R B : Type} [Field F] [Field K] [Algebra F K] [CommRing R] [Algebra F R]
    [CommRing B] [Algebra K B] (e : K ⊗[F] R ≃ₐ[K] B)
    (J : CompactificationOf (Over.mk (Spec.algebraMap F R)))
local notation "w" => (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom

def compactOpenOfScalarEquiv := (w) ≫ affineGeometricCompactOpen F K R J

theorem compactOpenOfScalarEquiv_square : IsPullback (Spec.map (CommRingCat.ofHom (baseChartRingMap e)))
    (compactOpenOfScalarEquiv e J) J.immersion (fieldBaseChangeProj (Over.mk J.toBase) K) := by
  apply (affineGeometricCompactOpen_square F K R J).of_iso' (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op)
    (.refl _) (.refl _) (.refl _) ?_ (by simp [compactOpenOfScalarEquiv]) (by simp) (by simp [fieldBaseChangeProj])
  simp only [Iso.refl_hom,Category.comp_id]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  rfl

instance : IsOpenImmersion (compactOpenOfScalarEquiv e J) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (compactOpenOfScalarEquiv_square e J) inferInstance

theorem compactOpenOfScalarEquiv_over :
    compactOpenOfScalarEquiv e J ≫ pullback.snd J.toBase (specAlgebraMap F K) = Spec.algebraMap K B := by
  unfold compactOpenOfScalarEquiv affineGeometricCompactOpen
  rw [Category.assoc, IsPullback.lift_snd]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))

/-- Base change of the prescribed arithmetic compactification, with the
geometric chart identified by the specified scalar-extension isomorphism. -/
def compactificationOfScalarEquiv : TauCeti.Compactification (Spec.algebraMap K B) := by
  have : QuasiCompact (compactOpenOfScalarEquiv e J) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (compactOpenOfScalarEquiv_square e J) inferInstance
  exact TauCeti.Compactification.ofHom (compactOpenOfScalarEquiv e J)
    (pullback.snd J.toBase (specAlgebraMap F K)) (compactOpenOfScalarEquiv_over e J)

end Compactifications
end DimensionGrowth.Deligne
