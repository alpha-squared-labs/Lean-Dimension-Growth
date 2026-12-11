/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticLevelCompactBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricLevelDictionary
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalCurveResidueLevel

/-! The compact groups of the original descended residual curve system and
the first arithmetic level on its actual geometric compactification. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
open scoped TensorProduct MatrixGroups
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {k K : Type} [Field k] [Field K] [Algebra k K] (B : BigEtaleSite.{0}) {X Y : B.Scheme}
    [ConnectedSpace X.obj] [IsNoetherian X.obj] [ConnectedSpace Y.obj] [IrreducibleSpace Y.obj]
    (g : Y ⟶ X) (u : Y.obj ⟶ binaryProjectiveLine K) [IsOpenImmersion u]
    [∀ (n : ℕ) (S T : B.Scheme) (a : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B a).sheafPushforwardContinuous
        (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property)
        (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
    {r : ℕ} (ρ : EtaleFundamentalGroup X.obj ((curveGeometricGenericPoint K u).map g.hom) →* GL (Fin r) ℤ_[2])
    (hρ : Continuous ρ) (f : X.obj ⟶ Spec (.of k)) (J : CompactificationOf (Over.mk f))
    (c : binaryProjectiveLine K ≅ fieldBaseChange (Over.mk J.toBase) K)
    (sq : IsPullback g.hom (u ≫ c.hom) J.immersion (fieldBaseChangeProj (Over.mk J.toBase) K))
local notation "κ" => IsLocalRing.ResidueField ℤ_[2]
local notation "e₂" => PadicInt.residueField (p := 2)
local notation "F" => representationLAdicSheaf B X ((curveGeometricGenericPoint K u).map g.hom)
  (canonicalFiniteLocallyConstantAbelianSheafEquivalence B X ((curveGeometricGenericPoint K u).map g.hom)) ρ hρ
local notation "φ" => (curveModelGenericRestriction K u g.hom).toMonoidHom
local notation "H" d:arg => (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (ZMod 2)) (d : ℤ)).obj
  (compactSupportFrobeniusCohomology.{0,0} (ZMod 2) f J K (LAdicSheaf.levelComplex B X 2 (F) 0))

include c sq in
/-- The actual arithmetic compact group of precision one computes all compact groups
of a local system realizing the mod-two arithmetic monodromy on the original open. -/
def coordinateFirstLevel_compactEquiv
    (T : GenericCurveLocalSystem (S := ZMod 2) (W := Fin r → ZMod 2) K u
      ((levelRepresentation ρ 1).comp (φ))) (d : ℕ) :
    (fourierCompactModuleFunctor u (ZMod 2) d).obj T.F ≃ₗ[ZMod 2] (H d) := by
  let h : IsPullback (𝟙 Y.obj) u (u ≫ c.hom) c.hom := IsPullback.of_horiz_isIso ⟨by simp⟩
  let p : (fourierCompactModuleFunctor u (ZMod 2) d).obj T.F ≃+
      (fourierCompactModuleFunctor (u ≫ c.hom) (ZMod 2) d).obj T.F :=
    (sharedOpen_compactCohomology u (u ≫ c.hom) c.hom h T.F d).symm
  let e := arithmeticLevel_cartesianCompactEquiv f J g.hom (u ≫ c.hom) sq
    (LAdicSheaf.etaleLevel B X 2 (F) 0) T.F (arithmeticFirstLevel_pullbackIso B g u ρ hρ T) d
  exact (LinearEquiv.ofBijective (p.toAddMonoidHom.toZModLinearMap 2) p.bijective).trans e

local instance coordinateFirstResidueFinite : Finite (κ) := Finite.of_injective _ (e₂).injective
local instance coordinateFirstResidueChar : CharP (κ) 2 :=
  ((e₂).toRingHom.charP_iff (e₂).injective 2).mpr inferInstance

include c sq in
/-- With the original lattice residue field, all descended compact groups are
the first geometric arithmetic compact groups under the canonical residue field map. -/
def coordinateResidue_arithmeticCompactEquiv
    (A : GenericCurveLocalSystem K u (extendLattice (κ) (matrixRepresentation (ρ.comp (φ))))) (d : ℕ) :
    (fourierCompactModuleFunctor u (κ) d).obj A.F ≃ₗ[κ]
      (ModuleCat.restrictScalars.{1} (e₂).toRingHom).obj (H d) := by
  let T := (curveRestriction_firstLevelSystem K u g.hom ρ hρ).some
  let b := coordinateFirstLevel_compactEquiv B g u ρ hρ f J c sq T d
  let a := (binaryResidueFirstCompactIso ρ u (φ) A T d).toLinearEquiv
  refine a.trans { __ := b.toAddEquiv, map_smul' := ?_ }
  intro t v
  exact b.map_smul ((e₂) t) v
end DimensionGrowth.Fourier
