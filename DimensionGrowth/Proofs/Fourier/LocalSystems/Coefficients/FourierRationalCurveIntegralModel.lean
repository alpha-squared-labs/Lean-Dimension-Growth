/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveModelFromMonodromy
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveModelFromMonodromy
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTwistedTateRamification
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationSheaf

/-! Integral reduction of rational arithmetic monodromy on the coordinate curve. -/
public noncomputable section
open Matrix Module AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open scoped MatrixGroups TensorProduct ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FixedSquareEllipticOpen
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

/-- Coordinates after extending a free matrix representation along a coefficient algebra. -/
def matrixScalarCoordinates {R S G : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G]
    {r : ℕ} (ρ : G →* GL (Fin r) R) :
    (extendLattice S (matrixRepresentation ρ)).Equiv
      (matrixRepresentation ((Matrix.GeneralLinearGroup.map (algebraMap R S)).comp ρ)) := by
  refine .mk (TensorProduct.piScalarRight R S S (Fin r)) fun g ↦ ?_
  apply TensorProduct.AlgebraTensorModule.ext
  intro a v
  change TensorProduct.piScalarRight R S S (Fin r) (a ⊗ₜ[R] (matrixRepresentation ρ g v)) =
    matrixRepresentation _ g (TensorProduct.piScalarRight R S S (Fin r) (a ⊗ₜ[R] v))
  simp only [TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul,
    matrixRepresentation_apply,MonoidHom.comp_apply]
  ext i
  simp [Matrix.mulVec, dotProduct, Algebra.smul_def, Finset.sum_mul, mul_assoc]

private def conjugateMatrixCoordinates {S G : Type} [CommRing S] [Group G] {r : ℕ}
    (ρ σ : G →* GL (Fin r) S) (P : GL (Fin r) S) (conj : ∀ g, ρ g = P⁻¹ * σ g * P) :
    (matrixRepresentation ρ).Equiv (matrixRepresentation σ) := by
  refine .mk (Matrix.GeneralLinearGroup.toLin P).toLinearEquiv fun g ↦ ?_
  have eq : P * ρ g = σ g * P := by rw [conj]; simp [mul_assoc]
  apply LinearMap.ext
  intro v
  change P.val *ᵥ ((ρ g).val *ᵥ v) = (σ g).val *ᵥ (P.val *ᵥ v)
  simpa only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec] using congrArg (fun Q : GL (Fin r) S ↦ Q.val *ᵥ v) eq

/-- Restrict a stable integral model and its given rational representation along the
same group homomorphism. Their extensions to any rational coefficient algebra are
equivariantly isomorphic, including for a ramified geometric restriction. -/
def restrictedRationalLatticeEquiv {G : Type*} {H : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] {r : ℕ}
    (σ : G →* GL (Fin r) ℚ_[2]) (cont : Continuous σ) (φ : H →* G)
    (S : Type) [CommRing S] [Algebra ℚ_[2] S] [Algebra ℤ_[2] S] [IsScalarTower ℤ_[2] ℚ_[2] S] :
    (extendLattice S (matrixRepresentation ((integralModel σ cont).comp φ))).Equiv
      (extendLattice S (matrixRepresentation (σ.comp φ))) := by
  let P := (exists_conj_integral σ cont).choose
  let f := Matrix.GeneralLinearGroup.map (n := Fin r) (algebraMap ℚ_[2] S)
  refine (matrixScalarCoordinates _).trans ((conjugateMatrixCoordinates _ _ (f P) ?_).trans
    (matrixScalarCoordinates _).symm)
  intro h
  have eq := congrArg f (map_integralModel σ cont (φ h))
  rw [map_mul,map_mul,map_inv] at eq
  change Matrix.GeneralLinearGroup.map (algebraMap ℤ_[2] S) (integralModel σ cont (φ h)) = _
  rw [IsScalarTower.algebraMap_eq ℤ_[2] ℚ_[2] S]
  exact eq



/-- On a geometric coordinate open the characteristic-two reduction of a continuous
arithmetic lattice descends to a small lisse sheaf on that very open. -/
theorem curveRestriction_residueSystem
    (K S : Type) [Field K] [Field S] [Finite S] [CharP S 2] [Algebra ℤ_[2] S]
    {U X : Scheme.{0}} [ConnectedSpace X] [IrreducibleSpace U] [ConnectedSpace U]
    (u : U ⟶ binaryProjectiveLine K) [IsOpenImmersion u] (g : U ⟶ X) {r : ℕ}
    (ρ : EtaleFundamentalGroup X ((curveGeometricGenericPoint K u).map g) →* GL (Fin r) ℤ_[2])
    (hρ : Continuous ρ) :
    Nonempty (GenericCurveLocalSystem K u (extendLattice S
      (matrixRepresentation (ρ.comp (curveModelGenericRestriction K u g).toMonoidHom)))) := by
  let φ := curveModelGenericRestriction K u g
  let τ := matrixRepresentation (ρ.comp φ.toMonoidHom)
  have : Finite (S ⊗[ℤ_[2]] (Fin r → ℤ_[2])) := Module.finite_of_finite S
  apply (genericCurveLocalSystem_iff K u (extendLattice S τ)).mpr
  constructor
  · intro γ hγ
    have eq : φ γ = 1 := by
      change (etaleFundamentalGroupMap g (curveGeometricGenericPoint K u)) ((curveGenericMonodromy K u) γ) = 1
      rw [show (curveGenericMonodromy K u) γ = 1 from hγ, map_one]
    have one : τ γ = 1 := by
      change Matrix.toLinAlgEquiv' ((ρ (φ γ)).val) = _
      rw [eq,map_one,Units.val_one,map_one]
    change (Module.End.baseChangeHom ℤ_[2] S _ ) (τ γ) = 1
    rw [one,map_one]
  · apply openStabilizers_binaryReduction (Pi.basisFun ℤ_[2] (Fin r)) τ
    change Continuous (latticeMatrices (Pi.basisFun ℤ_[2] (Fin r)) (matrixRepresentation (ρ.comp φ.toMonoidHom)))
    rw [binaryMatrixCoordinates]
    exact hρ.comp φ.continuous

open CochainComplex.DerivedExtensionScalars
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false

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
  (σ : EtaleFundamentalGroup X.obj x →* GL (Fin r) ℚ_[2]) (hσ : Continuous σ)
  (restriction : GeometricGroup (Alg k) →ₜ* EtaleFundamentalGroup X.obj x)
  (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (p q : ℕ) [Fact p.Prime] [CharP k p]
  (card : Fintype.card k = p^q) (aux : 2 ≠ p)


local instance rationalCurveCompactGroup : CompactSpace (EtaleFundamentalGroup X.obj x) :=
  compactSpace_etaleFundamentalGroup X.obj x

local notation "F" => LAdicSheaf.ofRepresentation B X x
  (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x) σ hσ
local notation "rationalAction" => matrixRepresentation (σ.comp restriction.toMonoidHom)
local notation "integralAction" => matrixRepresentation ((integralModel σ hσ).comp restriction.toMonoidHom)

include B X x σ hσ restriction p q card aux in
/-- A rational arithmetic monodromy model of the original ranks and conductors gives an
integral reduction on the same coordinate function field. The finite-level comparisons
refer to the full tower of the original rational representation's sheaf. -/
theorem exists_curveReduction_of_rationalMonodromy
    (O : P → ValuationSubring (GenericPoint (Alg k)))
    (above : ∀ z, (O z).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
      (parameterPlace z.val).valuationSubring)
    (rank : E.curveRank L = r)
    (swan : ∀ z : P, (E.swan L z : ℝ≥0∞) = upperSwan (O z) (extendLattice Coeff (rationalAction)))
    (ranks : ∀ i : ℤ, finrank ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B X 2 f j (Alg k) (F) i) =
      if i = 0 then E.curveCompactRank L 0 else if i = 1 then E.curveCompactRank L 1
      else if i = 2 then E.curveCompactRank L 2 else 0) :
    ∃ Q : CurveReduction E L, Q.R = ℤ_[2] ∧ HEq Q.ρ (integralAction) ∧ Q.O = O ∧
      ∃ C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ, HEq Q.C C ∧
        ∀ n, Nonempty ((totalDerivedExtensionScalars.{0,0,1} (PadicInt.toZModPow (p := 2) (n+1))).functor.obj
          (DerivedCategory.Q.obj (((ModuleCat.uliftFunctor.{1,0} ℤ_[2]).mapHomologicalComplex _).obj C)) ≅
          DerivedCategory.Plus.ι.obj (compactSupportFrobeniusCohomology.{0,0}
            (ZMod (2^(n+1))) f j (Alg k) (LAdicSheaf.levelComplex B X 2 (F) n))) := by
  let e := restrictedRationalLatticeEquiv σ hσ restriction.toMonoidHom Coeff
  exact exists_curveReduction_of_etaleMonodromy B X E L x (integralModel σ hσ)
    (continuous_integralModel σ hσ) restriction f j p q card aux O above rank
    (fun z ↦ (swan z).trans (upperSwan_equiv e (O z)).symm) ranks

end DimensionGrowth.Fourier
