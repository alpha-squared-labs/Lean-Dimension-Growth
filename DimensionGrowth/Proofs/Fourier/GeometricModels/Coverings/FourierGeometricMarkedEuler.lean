/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricLatticeEuler
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierDescendedFirstArithmeticCohomology
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricResidualEuler
import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAdicGenericOpen
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveModelFromMonodromy

/-! Rational compact Euler characteristic for a continuous binary lattice on
the geometric marked line itself. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius Module
open scoped MatrixGroups TensorProduct ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FixedSquareEllipticOpen EtaleCompactSections ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard moduleCat_hasLimitsOfSize
attribute [local instance] signedAdicGenericAdjoint signedAdicGenericOverSheafify signedAdicGenericSheafify
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 5000
set_option quotPrecheck false
set_option autoImplicit false

variable {k : Type} [Field k] [Fintype k] (P : Finset (Point (Alg k) 2))
local notation "K" => Alg k
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "jU" => (coordinatePuncturedLine (Alg k) P).ι
local notation "f" => (jU) ≫ lineBase (K)

/-- The projective line compactifies its marked geometric open over the same field. -/
@[expose] def geometricMarkedCompactification : CompactificationOf (Over.mk (f)) :=
  ⟨StructuredArrow.mk (Y := Over.mk (lineBase (K))) (Over.homMk (jU) rfl),
    inferInstanceAs (IsOpenImmersion (jU)), lineProper (K)⟩

local notation "J" => geometricMarkedCompactification P
local instance : IsIso (specAlgebraMap (K) (K)) := by
  have eq : specAlgebraMap (K) (K) = 𝟙 _ := Spec.map_id (CommRingCat.of (K))
  exact eq ▸ inferInstance

local instance : IsIso (fieldBaseChangeProj (Over.mk (J).toBase) (K)) :=
  inferInstanceAs (IsIso (pullback.fst (J).toBase (specAlgebraMap (K) (K))))

/-- Comparison of the projective compactification with its identity field extension. -/
@[expose] def geometricMarkedSelfBaseChange : binaryProjectiveLine (K) ≅ fieldBaseChange (Over.mk (J).toBase) (K) :=
  (asIso (fieldBaseChangeProj (Over.mk (J).toBase) (K))).symm

omit [Fintype k] in
/-- The corresponding identity base change of the marked open is Cartesian. -/
theorem geometricMarkedSelfSquare : IsPullback (𝟙 (U)) ((jU) ≫ (geometricMarkedSelfBaseChange P).hom)
    (J).immersion (fieldBaseChangeProj (Over.mk (J).toBase) (K)) := by
  apply IsPullback.of_horiz_isIso
  constructor
  simp [geometricMarkedSelfBaseChange]
  rfl

local instance : IsProper (lineBase (K)) := lineProper (K)
local instance : LocallyOfFiniteType (lineBase (K)) := (lineProper (K)).toLocallyOfFiniteType
local instance : IsNoetherian (binaryProjectiveLine (K)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (lineBase (K))
  have := QuasiCompact.compactSpace_of_compactSpace (lineBase (K))
  exact {}
local instance : IsNoetherian (U) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (jU)
  have : CompactSpace (U) := TopologicalSpace.NoetherianSpace.compactSpace (coordinatePuncturedLine (K) P)
  exact {}

variable (B : BigEtaleSite.{0}) (size : B.Contains (coordinatePuncturedLine (Alg k) P).toScheme)
local notation "X" => B.obj (U) size
local notation "x" => (curveGeometricGenericPoint (K) (jU)).map (𝟙 (U))
local notation "π" => curveModelGenericRestriction (K) (jU) (𝟙 (U))
variable {r : ℕ} (τ : EtaleFundamentalGroup (coordinatePuncturedLine (Alg k) P).toScheme
    ((curveGeometricGenericPoint (Alg k) (coordinatePuncturedLine (Alg k) P).ι).map (𝟙 _)) →* GL (Fin r) ℤ_[2])
    (cont : Continuous τ)

local notation "κ" => IsLocalRing.ResidueField ℤ_[2]
local notation "e₂" => PadicInt.residueField (p := 2)
local instance : Finite (κ) := Finite.of_injective _ (e₂).injective
local instance : CharP (κ) 2 := ((e₂).toRingHom.charP_iff (e₂).injective 2).mpr inferInstance
local notation "act" => matrixRepresentation (τ.comp (π).toMonoidHom)
local notation "L" => representationLAdicSheaf B (X) (x)
  (canonicalFiniteLocallyConstantAbelianSheafEquivalence B (X) (x)) τ cont
local notation "H" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (X) 2 (f) (J) (K) (L) i
local notation "H₀" i:arg => compactSupportFrobeniusCohomologyGroup.{0,0} (ZMod 2) (f) (J) (K)
  (LAdicSheaf.levelComplex B (X) 2 (L) 0) i

/-- Reduction of the geometric representation compares its residual Euler
characteristic to its actual rational compact groups in degrees zero to two. -/
theorem geometricMarked_compactEuler (A : GenericCurveLocalSystem (K) (jU) (extendLattice (κ) (act))) :
    A.compactEuler = (finrank ℚ_[2] (H 0) : ℤ) - finrank ℚ_[2] (H 1) + finrank ℚ_[2] (H 2) := by
  have dim := (jU).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_eq (lineDimension (K))
  have same := geometricCurve_compactEuler_reduction B (X) (f) (J) (K) dim (L)
    (powExact_etaleLevel_representationLAdicSheaf B (X) (x) τ cont)
  have rank (i : ℕ) : finrank (κ) ((fourierCompactModuleFunctor (jU) (κ) i).obj A.F) =
      finrank (ZMod 2) (H₀ (i : ℤ)) := by
    let e := coordinateResidue_arithmeticCompactEquiv B (𝟙 (X)) (jU) τ cont (f) (J)
      (geometricMarkedSelfBaseChange P) (geometricMarkedSelfSquare P) A i
    have eq := lift_rank_eq_of_equiv_equiv (R := (κ)) (R' := ZMod 2) (M' := (H₀ (i : ℤ))) (e₂)
      e.toAddEquiv (e₂).bijective (fun a v ↦ e.map_smul a v)
    simpa only [Module.finrank,Cardinal.toNat_lift] using congrArg Cardinal.toNat eq
  unfold GenericCurveLocalSystem.compactEuler moduleCurveEuler
  rw [rank 0,rank 1,rank 2]
  exact same.symm

variable (O : P → ValuationSubring (GenericPoint (Alg k)))
  (above : ∀ z : P, (O z).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
    (parameterPlace z.val).valuationSubring)
  (p : ℕ) [Fact p.Prime] [CharP k p] (odd : p ≠ 2)

include cont in
private theorem geometricMarked_matrixContinuous :
    Continuous (latticeMatrices (Pi.basisFun ℤ_[2] (Fin r)) (act)) := by
  rw [show latticeMatrices (Pi.basisFun ℤ_[2] (Fin r)) (act) = τ.comp (π).toMonoidHom from binaryMatrixCoordinates _]
  exact cont.comp (π).continuous

include above cont odd in
/-- Every upper Swan conductor in the geometric lattice formula is finite. -/
theorem geometricMarked_swan_lt_top (z : P) : upperSwan (O z) (extendLattice Coeff (act)) < ⊤ :=
  upperSwan_binaryLattice_lt_top odd (Pi.basisFun ℤ_[2] (Fin r)) (act)
    (geometricMarked_matrixContinuous P τ cont)
    (parameterPlace z.val) (parameterPlace_surjective z.val) (O z) (above z)

include above odd in
/-- Grothendieck–Ogg–Shafarevich for the rational cohomology of a continuous
two-adic lattice defined directly on the geometric marked open. The upper
Swan conductor is taken at each specified prolongation. -/
theorem geometricMarked_eulerPoincare :
    (finrank ℚ_[2] (H 0) : ℝ) - finrank ℚ_[2] (H 1) + finrank ℚ_[2] (H 2) =
      (r : ℝ) * (2 - P.card) - ∑ z : P, (upperSwan (O z) (extendLattice Coeff (act))).toReal := by
  let ρ := extendLattice (κ) (act)
  obtain ⟨A⟩ := curveRestriction_residueSystem (K) (κ) (jU) (𝟙 (U)) τ cont
  have chi := geometricMarked_compactEuler P B size τ cont A
  let e := coordinatePunctureEquiv (K) P
  let := Fintype.ofEquiv P e
  have gos : A.eulerPoincare (O ∘ e.symm) := A.markedEulerPoincare P O above ρ (by
    simpa only [ringChar.eq k p] using odd)
  have count : Nat.card (punctures (K) (jU)) = P.card := (Nat.card_congr e.symm).trans (by simp)
  have swan (z : P) : coefficientSwan (O z) ρ = upperSwan (O z) (extendLattice Coeff (act)) :=
    (upperSwan_binaryLattice odd (Pi.basisFun ℤ_[2] (Fin r)) (act)
      (geometricMarked_matrixContinuous P τ cont)
      (parameterPlace z.val) (parameterPlace_surjective z.val) (O z) (above z)).symm
  unfold GenericCurveLocalSystem.eulerPoincare at gos
  rw [← Equiv.sum_comp e (fun z ↦ (coefficientSwan ((O ∘ e.symm) z) ρ).toReal),count,chi,
    Module.finrank_baseChange,Module.finrank_fin_fun] at gos
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,swan,Int.cast_sub,Int.cast_add,Int.cast_natCast] using gos

end DimensionGrowth.Fourier
