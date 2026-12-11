/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterOrderRationalization
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiRestrictedCoefficientRank
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzAdicTraitFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafRestrictionIsogeny

/-! The integral character order supplies one lattice in the restricted
Artin–Schreier representation. Its positive levels are the original
order quotients, with the fundamental group acting by the reduced character. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology
open scoped Classical Matrix MatrixGroups
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] characterOrder characterCoefficientField twoAdicLift

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "K" => ↥(characterCoefficientField ι ψ)
local notation "indices" => Fin (Module.finrank ℚ_[2] (K))

def phaseIntegralBasis : Module.Basis indices ℤ_[2] (O) := by
  let := Katz.ProjectivePencil.characterOrder_dyadicFree ι ψ
  exact Module.finBasisOfFinrankEq _ _ (characterOrder_fieldDegree ι ψ).symm

local notation "bInt" => phaseIntegralBasis ι ψ
local notation "bRat" => characterOrderFieldBasis ι ψ (bInt)
local notation "bStd" => Module.finBasis ℚ_[2] (K)
local notation "J" => Ideal.span ({(2:(O))} : Set (O))

def orderResidueCoordinates (n : ℕ) : characterOrderLevel ι ψ (n+1) ≃+ (indices → ZMod (2^(n+1))) :=
  (Katz.ProjectivePencil.orderLevelCoordinates ι ψ (bInt) (n+1)).toAddEquiv.trans
    (AddEquiv.piCongrRight fun _ ↦ EtaleSpecialization.coefficientTowerResidue 2 n)

theorem orderResidueCoordinates_mk (n : ℕ) (v : (O)) (i : indices) :
    orderResidueCoordinates ι ψ n (Ideal.Quotient.mk ((J)^(n+1)) v) i =
      PadicInt.toZModPow (p:=2) (n+1) ((bInt).repr v i) := by
  change EtaleSpecialization.coefficientTowerResidue 2 n
    (Katz.ProjectivePencil.orderLevelCoordinates ι ψ (bInt) (n+1) (Ideal.Quotient.mk ((J)^(n+1)) v) i) = _
  rw [Katz.ProjectivePencil.orderLevelCoordinates_mk]
  exact EtaleSpecialization.coefficientTowerResidue_mk 2 n _

theorem orderResidueCoordinates_transition (n : ℕ) (v : characterOrderLevel ι ψ (n+2)) :
    orderResidueCoordinates ι ψ n (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (n+1))) v) =
      levelReduction (n+1) (orderResidueCoordinates ι ψ (n+1) v) := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective v
  funext i
  rw [Ideal.Quotient.factor_mk, levelReduction_apply, orderResidueCoordinates_mk,
    orderResidueCoordinates_mk, levelRingHom_toZModPow]

variable {L A : Type} [Field L] [Fintype L] [Algebra k L] [CommRing A] [Algebra L A]
  [ConnectedSpace (Spec (.of A))] (P : A) (x : GeometricPoint (Spec (.of A)))
local notation "G" => EtaleFundamentalGroup (Spec (.of A)) x
local notation "χ" => (coefficientCharacter ι ψ).compAddMonoidHom (Algebra.trace k L).toAddMonoidHom
local notation "deck" => (Stacks.ArtinSchreier.torsorCover L A P).character x (fibreLift (k:=L) P x)

def orderPhaseMonodromy : (G) →* (O)ˣ :=
  (integralTraceCharacter ι ψ L).toMonoidHom.toHomUnits.comp (deck)⁻¹

theorem orderPhaseMonodromy_toField (g : (G)) :
    orderToCharacterField ι ψ (orderPhaseMonodromy (L:=L) ι ψ P x g) =
      character P (χ) x (fibreLift (k:=L) P x) g := by
  apply Subtype.ext
  exact integralTraceCharacter_value ι ψ L (((deck) g)⁻¹).toAdd

def orderPhaseRepresentation : (G) →* GL indices ℤ_[2] :=
  (Units.map (Algebra.leftMulMatrix (bInt)).toMonoidHom).comp (orderPhaseMonodromy (L:=L) ι ψ P x)

local notation "σ" => orderPhaseRepresentation (L:=L) ι ψ P x
local notation "ρ" => restrictedPhaseRepresentation 2 P (χ) x

theorem orderPhaseRepresentation_continuous : Continuous (σ) := by
  let : TopologicalSpace (Multiplicative L) := ⊥
  let : DiscreteTopology (Multiplicative L) := ⟨rfl⟩
  exact (continuous_of_discreteTopology (f := fun a : Multiplicative L ↦
    Units.map (Algebra.leftMulMatrix (bInt)).toMonoidHom ((integralTraceCharacter ι ψ L).toMonoidHom.toHomUnits a⁻¹))).comp
      ((Stacks.ArtinSchreier.torsorCover L A P).continuous_character x _)

/-- In the integral coordinates, all the finite levels carry multiplication
by the actual reduction of a single original character. -/
theorem orderResidueCoordinates_action (n : ℕ) (g : (G)) (v : characterOrderLevel ι ψ (n+1)) :
    orderResidueCoordinates ι ψ n (Ideal.Quotient.mk ((J)^(n+1))
      (orderPhaseMonodromy (L:=L) ι ψ P x g : (O)) * v) =
      levelRepresentation (σ) (n+1) g (orderResidueCoordinates ι ψ n v) := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective v
  funext i
  rw [← map_mul, orderResidueCoordinates_mk, levelRepresentation_apply]
  let a : (O) := orderPhaseMonodromy (L:=L) ι ψ P x g
  change _ = ((Algebra.leftMulMatrix (bInt) a).map _ *ᵥ _) i
  have coords : orderResidueCoordinates ι ψ n (Ideal.Quotient.mk ((J)^(n+1)) v) =
      (PadicInt.toZModPow (p:=2) (n+1)) ∘ (bInt).repr v := funext (orderResidueCoordinates_mk ι ψ n v)
  rw [coords, ← RingHom.map_mulVec, Algebra.leftMulMatrix_mulVec_repr]

def orderRepresentationBasisChange : GL indices ℚ_[2] :=
  ⟨(bStd).toMatrix (bRat), (bRat).toMatrix (bStd),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩

local notation "C" => orderRepresentationBasisChange ι ψ

theorem orderPhaseRepresentation_conjugate (g : (G)) :
    Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p:=2)) ((σ) g) =
      (C)⁻¹ * (ρ) g * (C) := by
  apply Units.ext
  change (Algebra.leftMulMatrix (bInt) _).map (algebraMap ℤ_[2] ℚ_[2]) =
    (bRat).toMatrix (bStd) * Algebra.leftMulMatrix (bStd) _ * (bStd).toMatrix (bRat)
  rw [← characterOrder_leftMulMatrix, orderPhaseMonodromy_toField, Algebra.leftMulMatrix_apply,
    Algebra.leftMulMatrix_apply, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

variable (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) [IsNoetherianRing A]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
local notation "U" => B.obj (Spec (.of A)) hA
local instance : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))
local notation "contZ" => orderPhaseRepresentation_continuous (L:=L) ι ψ P x
local notation "contQ" => restrictedPhaseRepresentation_continuous 2 P (χ) x
local notation "eqv" => canonicalFiniteLocallyConstantAbelianSheafEquivalence B (U) x

def orderPhaseAdicSheaf : LAdicSheaf B (U) 2 := by
  have := additive_canonicalFiniteLocallyConstantAbelianSheafEquivalence B (U) x
  exact representationLAdicSheaf B (U) x (eqv) (σ) (contZ)

local notation "orderSheaf" => orderPhaseAdicSheaf (L:=L) ι ψ P x B hA
local notation "ratSheaf" => LAdicSheaf.representationSheaf B (U) x (ρ) (contQ)

/-- The two integral lattices defining the order sheaf and the arithmetic
trace sheaf are isogenous, with the same exponent in all positive levels. -/
theorem orderPhaseAdicSheaf_isogeny :
    ∃ (φ : (orderSheaf) ⟶ (ratSheaf)) (η : (ratSheaf) ⟶ (orderSheaf)) (N : ℕ),
      φ ≫ η = (2^N) • 𝟙 _ ∧ η ≫ φ = (2^N) • 𝟙 _ := by
  have := additive_canonicalFiniteLocallyConstantAbelianSheafEquivalence B (U) x
  let := compactSpace_etaleFundamentalGroup (U).obj x
  let T := (exists_conj_integral (ρ) (contQ)).choose
  refine exists_representationLAdicSheaf_isogeny_of_conj B (U) x (eqv) (contZ)
    (continuous_integralModel (ρ) (contQ)) ((C)⁻¹ * T) ?_
  intro g
  change ((Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p:=2))) (integralModel (ρ) (contQ) g)).val =
    (((((C)⁻¹ * T)⁻¹) * (Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p:=2)) ((σ) g))) * ((C)⁻¹ * T)).val
  apply congrArg Units.val
  rw [map_integralModel, orderPhaseRepresentation_conjugate]
  change T⁻¹ * _ * T = _
  group

variable [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (2^(n+1))))]
  (j : CompactificationOf (Over.mk (Spec.algebraMap L A))) (i : ℤ)

/-- The compact ranks obtained with the original order lattice agree after
rationalization with the ranks used to prove the arithmetic Euler estimate. -/
theorem orderPhaseAdicSheaf_finrank :
    Module.finrank ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (U) 2
      (Spec.algebraMap L A) j (AlgebraicClosure L) (orderSheaf) i) =
    Module.finrank ℚ_[2] (K) * restrictedPhase_coefficientRank 2 P (χ) x B hA j i := by
  obtain ⟨φ,η,N,hφ,hη⟩ := orderPhaseAdicSheaf_isogeny (L:=L) ι ψ P x B hA
  exact (LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso B (U) 2 _
    j (AlgebraicClosure L) φ η N hφ hη i).toLinearEquiv.finrank_eq.trans
      (restrictedPhase_finrank 2 P (χ) x B hA j i)

end DimensionGrowth.BettiPhaseGraph
