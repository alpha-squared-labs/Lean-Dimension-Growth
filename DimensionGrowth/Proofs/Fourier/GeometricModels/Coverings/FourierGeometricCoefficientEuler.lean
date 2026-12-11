/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricMarkedEuler
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientRestrictionSwan
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCoefficientDescent
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedCurveComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonAffineLineLinear
import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAdicGenericOpen
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveModelFromMonodromy

/-! Compact Euler characteristics and local conductors of finite and algebraic
two-adic coefficient systems on the geometric marked open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius Module
open scoped MatrixGroups TensorProduct ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FixedSquareEllipticOpen EtaleCompactSections ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard moduleCat_hasLimitsOfSize
attribute [local instance] signedAdicGenericAdjoint signedAdicGenericOverSheafify signedAdicGenericSheafify
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 5000
set_option quotPrecheck false
set_option autoImplicit false

variable {k : Type} [Field k] [Fintype k] (P : Finset (Point (Alg k) 2))
local notation "K" => Alg k
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "jU" => (coordinatePuncturedLine (Alg k) P).ι
local notation "f" => (jU) ≫ lineBase (K)
local notation "J" => geometricMarkedCompactification P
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
local notation "κ" => IsLocalRing.ResidueField ℤ_[2]
local notation "e₂" => PadicInt.residueField (p := 2)
local instance : Finite (κ) := Finite.of_injective _ (e₂).injective
local instance : CharP (κ) 2 := ((e₂).toRingHom.charP_iff (e₂).injective 2).mpr inferInstance

variable {r : ℕ} (F : Type) [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
    {d : ℕ} (b : Basis (Fin d) ℚ_[2] F)
    (σ : EtaleFundamentalGroup (coordinatePuncturedLine (Alg k) P).toScheme
      ((curveGeometricGenericPoint (Alg k) (coordinatePuncturedLine (Alg k) P).ι).map (𝟙 _)) →* GL (Fin r) F)
    (cont : Continuous (restrictScalarsRep b σ))
local notation "S" => restrictScalarsRepCoefficientSheaf B (X) (x) b σ cont
local notation "H" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (X) 2 (f) (J) (K) (S).toLAdicSheaf i
local notation "V" => (κ) ⊗[ℤ_[2]] (Fin (r*d) → ℤ_[2])

/-- The actual rational compact cohomology of the given geometric representation,
with its coefficient-field action. -/
@[expose] def geometricCoefficientCompactCohomology (i : ℤ) : ModuleCat.{1} F :=
  letI := (S).rationalCohomologyModule (f) (J) (K) i F
  ModuleCat.of F (H i)

omit [Fintype k] [FiniteDimensional ℚ_[2] F] in
/-- The geometric perfect tower gives finite dimension in each degree over
the coefficient field, including for infinite geometric monodromy. -/
theorem geometricCoefficient_compactFinite (i : ℤ) :
    FiniteDimensional F (geometricCoefficientCompactCohomology P B size F b σ cont i) := by
  let τ := integralModel (restrictScalarsRep b σ) cont
  let hτ := continuous_integralModel (restrictScalarsRep b σ) cont
  let L := (S).toLAdicSheaf
  let flat := powExact_etaleLevel_representationLAdicSheaf B (X) (x) τ hτ
  have dim := (jU).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans_eq (lineDimension (K))
  let e := geometricCurveCohomologySystemIso B (X) 2 (f) (J) (K) dim L flat i
  let : FiniteDimensional ℚ_[2] (H i) := LAdicSheaf.finite_rationalGeometricCompactlySupportedCohomology_of_iso
    B (X) 2 (f) (J) (K) L _ i e
  let := (S).rationalCohomologyModule (f) (J) (K) i F
  let := (S).rationalCohomologyModule_isScalarTower (f) (J) (K) i F (algebraMap_conjIntegralSubring_algebraMap _ _)
  exact Module.Finite.of_restrictScalars_finite ℚ_[2] F (H i)

local notation "rk" i:arg => finrank F (geometricCoefficientCompactCohomology P B size F b σ cont i)
variable (O : P → ValuationSubring (GenericPoint (Alg k)))
  (above : ∀ z : P, (O z).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
    (parameterPlace z.val).valuationSubring)
  (p : ℕ) [Fact p.Prime] [CharP k p] (odd : p ≠ 2)

include above odd in
/-- One residual local system compares the compact Euler characteristic and
each specified local Swan conductor with the field degree as common factor. -/
theorem geometricCoefficient_residualComparison :
    ∃ (ρ : Representation (κ) (GeometricGroup (K)) (V)) (A : GenericCurveLocalSystem (K) (jU) ρ),
      A.compactEuler = (d : ℤ) * ((rk 0 : ℤ) - rk 1 + rk 2) ∧
      ∀ z : P, coefficientSwan (O z) ρ =
        (d : ℝ≥0∞) * coefficientSwan (O z) (matrixRepresentation (σ.comp (π).toMonoidHom)) := by
  let τ := integralModel (restrictScalarsRep b σ) cont
  let hτ : Continuous τ := continuous_integralModel (restrictScalarsRep b σ) cont
  let φ := (π).toMonoidHom
  let act := matrixRepresentation (τ.comp φ)
  let ρ := extendLattice (κ) act
  obtain ⟨A⟩ := curveRestriction_residueSystem (K) (κ) (jU) (𝟙 (U)) τ hτ
  refine ⟨ρ,A,?_,?_⟩
  · have eq := geometricMarked_compactEuler P B size τ hτ A
    change A.compactEuler = (finrank ℚ_[2] (H 0) : ℤ) - finrank ℚ_[2] (H 1) + finrank ℚ_[2] (H 2) at eq
    have row (i : ℤ) : finrank ℚ_[2] (H i) = d * rk i := by
      let := (S).rationalCohomologyModule (f) (J) (K) i F
      let := (S).rationalCohomologyModule_isScalarTower (f) (J) (K) i F (algebraMap_conjIntegralSubring_algebraMap _ _)
      rw [← Module.finrank_mul_finrank ℚ_[2] F (H i),Module.finrank_eq_card_basis b,Fintype.card_fin]
      rfl
    rw [eq,row,row,row]
    push_cast
    ring
  · intro z
    have eq := upperSwan_binaryLattice odd (Pi.basisFun ℤ_[2] (Fin (r*d))) act
      (by
        rw [show latticeMatrices (Pi.basisFun ℤ_[2] (Fin (r*d))) act = τ.comp φ from binaryMatrixCoordinates _]
        exact hτ.comp (π).continuous)
      (parameterPlace z.val) (parameterPlace_surjective z.val) (O z) (above z)
    have same := upperSwan_equiv (restrictedRationalLatticeEquiv (restrictScalarsRep b σ) cont φ Coeff) (O z)
    exact eq.symm.trans (same.trans (coefficientSwan_restrictScalarsMatrices b (σ.comp φ) (O z)))

include above odd cont in
/-- Each absolute conductor of the finite-coefficient-field representation is finite. -/
theorem geometricCoefficient_swan_lt_top (z : P) :
    coefficientSwan (O z) (matrixRepresentation (σ.comp (π).toMonoidHom)) < ⊤ := by
  let τ := integralModel (restrictScalarsRep b σ) cont
  let hτ : Continuous τ := continuous_integralModel (restrictScalarsRep b σ) cont
  let φ := (π).toMonoidHom
  have fin := geometricMarked_swan_lt_top P τ hτ O above p odd z
  have same := upperSwan_equiv (restrictedRationalLatticeEquiv (restrictScalarsRep b σ) cont φ Coeff) (O z)
  have rel := same.trans (coefficientSwan_restrictScalarsMatrices b (σ.comp φ) (O z))
  have hd : 0 < d := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin d) ▸ Module.finrank_pos
  by_contra! bad
  rw [rel,top_unique bad,ENNReal.mul_top (by exact_mod_cast hd.ne' : (d : ℝ≥0∞) ≠ 0)] at fin
  exact lt_irrefl _ fin

include above odd in
/-- Grothendieck–Ogg–Shafarevich with compact dimensions over the finite
coefficient field and the Swan integrals of the actual geometric monodromy. -/
theorem geometricCoefficient_eulerPoincare :
    (rk 0 : ℝ) - rk 1 + rk 2 = (r : ℝ) * (2 - P.card) -
      ∑ z : P, (coefficientSwan (O z) (matrixRepresentation (σ.comp (π).toMonoidHom))).toReal := by
  obtain ⟨ρ,A,cmp,swan⟩ := geometricCoefficient_residualComparison P B size F b σ cont O above p odd
  let e := coordinatePunctureEquiv (K) P
  let := Fintype.ofEquiv P e
  have gos : A.eulerPoincare (O ∘ e.symm) := A.markedEulerPoincare P O above ρ (by
    simpa only [ringChar.eq k p] using odd)
  have count : Nat.card (punctures (K) (jU)) = P.card := (Nat.card_congr e.symm).trans (by simp)
  unfold GenericCurveLocalSystem.eulerPoincare at gos
  rw [← Equiv.sum_comp e (fun z ↦ (coefficientSwan ((O ∘ e.symm) z) ρ).toReal), count, cmp,
    Module.finrank_baseChange,Module.finrank_fin_fun] at gos
  simp only [Function.comp_apply,Equiv.symm_apply_apply,swan,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    Nat.cast_mul,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast, ← Finset.mul_sum] at gos
  have hd : 0 < d := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin d) ▸ Module.finrank_pos
  apply mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)
  linear_combination gos

include above odd in
/-- Identifying the common curve system with this geometric representation in
generic rank, puncture conductors and compact Euler characteristic suffices
for its marked residual comparison. -/
theorem markedResidualComparison_of_geometricCoefficientEuler
    (E : EtaleData) (L : E.curveSystem k P) (rank : E.curveRank L = r)
    (swan : ∀ z : P, (E.swan L z : ℝ≥0∞) = coefficientSwan (O z) (matrixRepresentation (σ.comp (π).toMonoidHom)))
    (euler : (rk 0 : ℤ) - rk 1 + rk 2 =
      (E.curveCompactRank L 0 : ℤ) - E.curveCompactRank L 1 + E.curveCompactRank L 2) :
    Nonempty (MarkedResidualComparison L) := by
  obtain ⟨ρ,A,cmp,cond⟩ := geometricCoefficient_residualComparison P B size F b σ cont O above p odd
  have degree : finrank ℚ_[2] F = d := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin d)
  refine ⟨{ «S» := (κ), «V» := (V), ρ := ρ, system := A, places := O, above := above, degree := d,
            positive := degree ▸ Module.finrank_pos, rank := ?_, swan := ?_, compact := ?_ }⟩
  · rw [Module.finrank_baseChange,Module.finrank_fin_fun,rank,Nat.mul_comm]
  · intro z
    rw [cond z,← swan z,Nat.cast_mul]
  · rw [cmp,euler]

section Algebraic

variable (ρ : EtaleFundamentalGroup (coordinatePuncturedLine (Alg k) P).toScheme
      ((curveGeometricGenericPoint (Alg k) (coordinatePuncturedLine (Alg k) P).ι).map (𝟙 _)) →* GL (Fin r) (PadicAlgCl 2))

/-- A finite field of definition with coordinatewise recovery of the original
geometric representation. -/
structure GeometricCoefficientModel where
  fieldOfDefinition : IntermediateField ℚ_[2] (PadicAlgCl 2)
  [finite : FiniteDimensional ℚ_[2] fieldOfDefinition]
  model : EtaleFundamentalGroup (U) (x) →* GL (Fin r) fieldOfDefinition
  continuous : Continuous model
  original : (Matrix.GeneralLinearGroup.map fieldOfDefinition.val.toRingHom).comp model = ρ

attribute [local instance] GeometricCoefficientModel.finite

/-- Every continuous algebraic two-adic geometric representation has a finite
model in its original coordinates. -/
def GeometricCoefficientModel.ofContinuous (hρ : Continuous ρ) : GeometricCoefficientModel P ρ :=
  Classical.choice (by
    obtain ⟨F,fd,τ,hτ,eq⟩ := compactRepresentation_finiteCoefficientModel 2 ρ hρ
    exact ⟨{fieldOfDefinition := F, finite := fd, model := τ, continuous := hτ, original := eq}⟩)

variable (M : GeometricCoefficientModel P ρ)
local notation "bM" => finBasis ℚ_[2] M.fieldOfDefinition
local notation "hM" => continuous_restrictScalarsMatrices (bM) M.model M.continuous
local notation "HM" i:arg => geometricCoefficientCompactCohomology P B size M.fieldOfDefinition (bM) M.model (hM) i

/-- Compact cohomology with algebraic coefficients from the genuine compact
groups of a finite field of definition. -/
@[expose] def GeometricCoefficientModel.compactCohomology (i : ℤ) : ModuleCat.{1} (PadicAlgCl 2) :=
  ModuleCat.of (PadicAlgCl 2) ((PadicAlgCl 2) ⊗[M.fieldOfDefinition] (HM i))

local notation "ar" i:arg => finrank (PadicAlgCl 2) (M.compactCohomology P B size ρ i)

omit [Fintype k] in
/-- The compact groups after extension to algebraic coefficients remain
finite-dimensional in every degree. -/
theorem GeometricCoefficientModel.compactFinite (i : ℤ) :
    FiniteDimensional (PadicAlgCl 2) (M.compactCohomology P B size ρ i) := by
  let := geometricCoefficient_compactFinite P B size M.fieldOfDefinition (bM) M.model (hM) i
  change Module.Finite (PadicAlgCl 2) ((PadicAlgCl 2) ⊗[M.fieldOfDefinition] (HM i))
  infer_instance

omit [Fintype k] in
/-- Extension of the coefficient field preserves each compact dimension of
the chosen model, in all degrees. -/
theorem GeometricCoefficientModel.compactRank_eq (i : ℤ) : ar i = finrank M.fieldOfDefinition (HM i) :=
  Module.finrank_baseChange

omit [Fintype k] in
/-- The original algebraic monodromy and its finite model have the same
absolute Swan integral at every prolongation. -/
theorem GeometricCoefficientModel.swan_eq (z : P) :
    coefficientSwan (O z) (matrixRepresentation (ρ.comp (π).toMonoidHom)) =
      coefficientSwan (O z) (matrixRepresentation (M.model.comp (π).toMonoidHom)) := by
  let v := M.model.comp (π).toMonoidHom
  have recover : (Matrix.GeneralLinearGroup.map (algebraMap M.fieldOfDefinition (PadicAlgCl 2))).comp v =
      ρ.comp (π).toMonoidHom := congrArg (fun a ↦ a.comp (π).toMonoidHom) M.original
  rw [← recover,← coefficientSwan_equiv _ (matrixScalarCoordinates v),coefficientSwan_fieldExtension]

include above odd M in
/-- Finiteness of each conductor of the original algebraic representation. -/
theorem GeometricCoefficientModel.swan_lt_top (z : P) :
    coefficientSwan (O z) (matrixRepresentation (ρ.comp (π).toMonoidHom)) < ⊤ := by
  rw [M.swan_eq P O ρ z]
  exact geometricCoefficient_swan_lt_top P M.fieldOfDefinition (bM) M.model (hM) O above p odd z

include above odd in
/-- The compact groups of every finite model, extended to the algebraic
closure of the two-adic field, satisfy the Euler formula with the conductors
computed on the original representation in its original coordinates. -/
theorem GeometricCoefficientModel.eulerPoincare :
    (ar 0 : ℝ) - ar 1 + ar 2 = (r : ℝ) * (2 - P.card) -
      ∑ z : P, (coefficientSwan (O z) (matrixRepresentation (ρ.comp (π).toMonoidHom))).toReal := by
  simp only [GeometricCoefficientModel.compactRank_eq,M.swan_eq P O ρ]
  exact geometricCoefficient_eulerPoincare P B size M.fieldOfDefinition (bM) M.model (hM) O above p odd

include odd in
/-- The compact Euler characteristic is independent of the finite field of
definition and of the choice of continuous model in the original coordinates. -/
theorem GeometricCoefficientModel.compactEuler_eq (N : GeometricCoefficientModel P ρ) :
    (ar 0 : ℤ) - ar 1 + ar 2 =
      (finrank (PadicAlgCl 2) (N.compactCohomology P B size ρ 0) : ℤ) -
      finrank (PadicAlgCl 2) (N.compactCohomology P B size ρ 1) +
      finrank (PadicAlgCl 2) (N.compactCohomology P B size ρ 2) := by
  let O' (z : P) := extendedParameterPlace z.val
  have lift (z : P) := extendedParameterPlace_over z.val
  exact_mod_cast (M.eulerPoincare P B size O' lift p odd ρ).trans (N.eulerPoincare P B size O' lift p odd ρ).symm

include above odd in
/-- Comparing the common system with the algebraic geometric representation
needs its generic rank, each original Swan conductor and one compact Euler
characteristic computed with any finite model. -/
theorem GeometricCoefficientModel.markedResidualComparison
    (E : EtaleData) (L : E.curveSystem k P) (rank : E.curveRank L = r)
    (swan : ∀ z : P, (E.swan L z : ℝ≥0∞) = coefficientSwan (O z) (matrixRepresentation (ρ.comp (π).toMonoidHom)))
    (euler : (ar 0 : ℤ) - ar 1 + ar 2 =
      (E.curveCompactRank L 0 : ℤ) - E.curveCompactRank L 1 + E.curveCompactRank L 2) :
    Nonempty (MarkedResidualComparison L) := by
  apply markedResidualComparison_of_geometricCoefficientEuler P B size M.fieldOfDefinition (bM) M.model (hM)
    O above p odd E L rank
  · intro z
    exact (swan z).trans (M.swan_eq P O ρ z)
  · simpa only [GeometricCoefficientModel.compactRank_eq] using euler

include above odd in
/-- The geometric Euler formula starting just from a continuous algebraic
two-adic representation. -/
theorem geometricAlgebraic_eulerPoincare (hρ : Continuous ρ) :
    let M := GeometricCoefficientModel.ofContinuous P ρ hρ
    let rank (i : ℤ) := finrank (PadicAlgCl 2) (M.compactCohomology P B size ρ i)
    (rank 0 : ℝ) - rank 1 + rank 2 = (r : ℝ) * (2 - P.card) -
      ∑ z : P, (coefficientSwan (O z) (matrixRepresentation (ρ.comp (π).toMonoidHom))).toReal :=
  (GeometricCoefficientModel.ofContinuous P ρ hρ).eulerPoincare P B size O above p odd ρ

end Algebraic
end DimensionGrowth.Fourier
