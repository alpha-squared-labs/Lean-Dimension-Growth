/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveIntegralModel
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveResidualSheaf
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierWildLattice
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierWildLattice
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.MatrixCoinvariantFrobenius

/-! Construction of the integral curve reduction for the shared realization
from one geometric restriction of a continuous integral monodromy. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Module
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct ENNReal MatrixGroups
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FixedSquareEllipticOpen
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Taking the standard basis recovers the original integral matrices. -/
theorem binaryMatrixCoordinates {G : Type} [Group G] {r : ℕ} (ρ : G →* GL (Fin r) ℤ_[2]) :
    latticeMatrices (Pi.basisFun ℤ_[2] (Fin r)) (matrixRepresentation ρ) = ρ := by
  ext1 g
  apply Units.ext
  change LinearMap.toMatrix (Pi.basisFun ℤ_[2] _) (Pi.basisFun ℤ_[2] _) _ = _
  exact Matrix.toMatrix'_mulVecLin (ρ g).val

/-- The reduction constructed from the given binary lattice and the given compact
complex. Its representation, coefficient field and complex remain available for
comparison with the first finite level. -/
@[expose] def binaryMatrixCurveReduction
    {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)} (E : EtaleData) (L : E.curveSystem k P)
    {p r : ℕ} [Fact p.Prime] [CharP k p] (aux : 2 ≠ p)
    (σ : GeometricGroup (Alg k) →* GL (Fin r) ℤ_[2]) (hσ : Continuous σ)
    (O : P → ValuationSubring (GenericPoint (Alg k)))
    (above : ∀ z, (O z).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
      (parameterPlace z.val).valuationSubring)
    (rank : E.curveRank L = r)
    (swan : ∀ z : P, (E.swan L z : ℝ≥0∞) = upperSwan (O z) (extendLattice Coeff (matrixRepresentation σ)))
    (C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ)
    (free : ∀ i, Module.Free ℤ_[2] (C.X i)) (finite : ∀ i, Module.Finite ℤ_[2] (C.X i))
    (bounded : {i | ¬ IsZero (C.X i)}.Finite)
    (ranks : ∀ i : ℤ, finrank Coeff ((specializeComplex (algebraMap ℤ_[2] Coeff) C).homology i) =
      if i = 0 then E.curveCompactRank L 0 else if i = 1 then E.curveCompactRank L 1
      else if i = 2 then E.curveCompactRank L 2 else 0) : CurveReduction E L := by
  let e := PadicInt.residueField (p := 2)
  have : Finite (IsLocalRing.ResidueField ℤ_[2]) := Finite.of_injective _ e.injective
  have : CharP (IsLocalRing.ResidueField ℤ_[2]) 2 := (e.toRingHom.charP_iff e.injective 2).mpr inferInstance
  have : CharP (Alg k) p := charP_of_injective_algebraMap (algebraMap k (Alg k)).injective p
  refine { R := ℤ_[2], ring := inferInstance, localRing := inferInstance, coefficients := inferInstance
           residueFinite := inferInstance, residueCharacteristic := inferInstance
           V := Fin r → ℤ_[2], additive := inferInstance, moduleSpace := inferInstance
           free := inferInstance, finite := inferInstance, ρ := matrixRepresentation σ
           rank := rank.trans (by simp), O := O, wild := ?_, conductors := swan
           C := C, termFree := free, termFinite := finite, bounded := bounded, compact := ranks }
  apply curveWildQuotients (p := p) aux.symm (Pi.basisFun ℤ_[2] (Fin r)) _ _
    (fun z : P ↦ parameterPlace z.val) (fun z ↦ parameterPlace_surjective z.val) O above
  rwa [binaryMatrixCoordinates]

/-- Restrict an arithmetic integral representation to the absolute Galois
group of the original coordinate field via the geometric punctured curve. -/
def curveModelGenericRestriction (K : Type) [Field K] {U X : Scheme.{0}} [ConnectedSpace X]
    (u : U ⟶ binaryProjectiveLine K)
    [IsOpenImmersion u] [IrreducibleSpace U] [ConnectedSpace U] (g : U ⟶ X) :
    GeometricGroup K →ₜ* EtaleFundamentalGroup X ((curveGeometricGenericPoint K u).map g) :=
  (etaleFundamentalGroupMap g (curveGeometricGenericPoint K u)).comp (curveGenericMonodromy K u)

variable (B : BigEtaleSite.{0}) (X : B.Scheme)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S), ((smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (Y : B.Scheme) (V : SmallEtale B Y.obj Y.property),
    HasWeakSheafify ((SmallEtale.topology B Y.obj Y.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [IsNoetherian X.obj] [ConnectedSpace X.obj]
  {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)} (E : EtaleData) (L : E.curveSystem k P)
variable (x : GeometricPoint X.obj) {r : ℕ}
  (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℤ_[2]) (hρ : Continuous ρ)
  (restriction : GeometricGroup (Alg k) →ₜ* EtaleFundamentalGroup X.obj x)
  (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (p q : ℕ) [Fact p.Prime] [CharP k p]
  (card : Fintype.card k = p^q) (aux : 2 ≠ p)

local notation "F" => representationLAdicSheaf B X x
  (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) ρ hρ
local notation "rat" i => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j (Alg k) (F) i
local notation "mat" => ρ.comp restriction.toMonoidHom
local notation "action" => matrixRepresentation (mat)

include B X x ρ hρ restriction p q card aux in
/-- For the original curve system it suffices to compare the generic rank,
puncture Swan conductors and rational compact ranks with the same integral
representation. The resulting curve reduction uses a bounded free complex
whose reductions calculate the compact cohomology of this representation
at all finite precisions. -/
theorem exists_curveReduction_of_etaleMonodromy
    (O : P → ValuationSubring (GenericPoint (Alg k)))
    (above : ∀ z, (O z).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
      (parameterPlace z.val).valuationSubring)
    (rank : E.curveRank L = r)
    (swan : ∀ z : P, (E.swan L z : ℝ≥0∞) = upperSwan (O z) (extendLattice Coeff (action)))
    (ranks : ∀ i : ℤ, finrank ℚ_[2] (rat i) =
      if i = 0 then E.curveCompactRank L 0 else if i = 1 then E.curveCompactRank L 1
      else if i = 2 then E.curveCompactRank L 2 else 0) :
    ∃ Q : CurveReduction E L, Q.R = ℤ_[2] ∧ HEq Q.ρ (action) ∧ Q.O = O ∧
      ∃ C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ, HEq Q.C C ∧
        ∀ n, Nonempty ((totalDerivedExtensionScalars.{0,0,1} (PadicInt.toZModPow (p := 2) (n+1))).functor.obj
          (DerivedCategory.Q.obj (((ModuleCat.uliftFunctor.{1,0} ℤ_[2]).mapHomologicalComplex _).obj C)) ≅
          DerivedCategory.Plus.ι.obj (compactSupportFrobeniusCohomology.{0,0}
            (ZMod (2^(n+1))) f j (Alg k) (LAdicSheaf.levelComplex B X 2 (F) n))) := by
  obtain ⟨C,free,finite,bounded,levels,_,compare⟩ :=
    etaleRepresentation_compactIntegralModel B X x ρ hρ f j p q card aux
  let Q := binaryMatrixCurveReduction E L aux (mat) (hρ.comp restriction.continuous) O above rank swan
    C free finite bounded (fun i ↦ (compare Coeff i).trans (ranks i))
  exact ⟨Q,rfl,HEq.rfl,rfl,C,HEq.rfl,levels⟩

end DimensionGrowth.Fourier
