/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalCurveIntegralModel
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateConstituents
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveRestrictedCharacters
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateConstituents
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveRestrictedCharacters
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationLevels
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveModelFromMonodromy

/-! The special fibre of an integral binary lattice and the first finite
monodromy layer on the very same group. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Matrix
open scoped TensorProduct MatrixGroups
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "κ" => IsLocalRing.ResidueField ℤ_[2]
local notation "e" => PadicInt.residueField (p := 2)

local instance binaryResidueForward : RingHomInvPair (e).toRingHom (e).symm.toRingHom :=
  ⟨by ext x; exact (e).symm_apply_apply x, by ext x; exact (e).apply_symm_apply x⟩
local instance binaryResidueBackward : RingHomInvPair (e).symm.toRingHom (e).toRingHom :=
  ⟨by ext x; exact (e).apply_symm_apply x, by ext x; exact (e).symm_apply_apply x⟩

private theorem firstReduction :
    PadicInt.toZModPow (p := 2) 1 = (e).toRingHom.comp (IsLocalRing.residue _) := by
  rw [← PadicInt.toZMod_eq_residueField_comp_residue]
  apply ZMod.ringHom_eq_of_ker_eq
  rw [PadicInt.ker_toZModPow,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p]
  simp

private def residueCoordinates (r : ℕ) : (Fin r → κ) ≃ₛₗ[(e).toRingHom] (Fin r → ZMod 2) where
  __ := AddEquiv.piCongrRight fun _ ↦ (e).toAddEquiv
  map_smul' a v := funext fun i ↦ (e).map_mul a (v i)

variable {G : Type*} [Group G] {H : Type} [Group H] {r : ℕ}
    (ρ : G →* GL (Fin r) ℤ_[2]) (φ : H →* G)

/-- The residue field of the integral curve model identifies with the coefficient field of
the Stacks precision-one representation, after restricting the arithmetic action. -/
def binaryResidueLevelFibre :
    (κ ⊗[ℤ_[2]] (Fin r → ℤ_[2])) ≃ₛₗ[(e).toRingHom] (Fin r → ZMod (2^1)) :=
  (matrixScalarCoordinates (S := κ) (ρ.comp φ)).toLinearEquiv.trans (residueCoordinates r)

/-- The identified fibre has precisely the group action used to build the first finite
étale sheaf in the arithmetic tower. -/
theorem binaryResidueLevelFibre_action (g : H) (v : κ ⊗[ℤ_[2]] (Fin r → ℤ_[2])) :
    binaryResidueLevelFibre ρ φ (extendLattice κ (matrixRepresentation (ρ.comp φ)) g v) =
      levelRepresentation ρ 1 (φ g) (binaryResidueLevelFibre ρ φ v) := by
  let d := matrixScalarCoordinates (S := κ) (ρ.comp φ)
  have eq := Representation.IntertwiningMap.isIntertwining _ _ d.toIntertwiningMap g v
  change residueCoordinates r (d (extendLattice κ (matrixRepresentation (ρ.comp φ)) g v)) = _
  change d (extendLattice κ (matrixRepresentation (ρ.comp φ)) g v) = _ at eq
  rw [eq, levelRepresentation_apply]
  ext i
  let M := (ρ (φ g)).val
  change (e).toRingHom (((M.map (IsLocalRing.residue _)) *ᵥ d v) i) =
    (M.map (PadicInt.toZModPow (p := 2) 1) *ᵥ ((e).toRingHom ∘ (d v))) i
  rw [(e).toRingHom.map_mulVec]
  have mc : (M.map (IsLocalRing.residue ℤ_[2])).map (e).toRingHom = M.map (PadicInt.toZModPow 1) := by
    ext a b
    exact (DFunLike.congr_fun firstReduction (M a b)).symm
  rw [mc]


/-- The actual precision-one representation used in the arithmetic tower gives a
small lisse local system after restriction to the specified geometric open. -/
theorem curveRestriction_firstLevelSystem (K : Type) [Field K]
    {U X : AlgebraicGeometry.Scheme.{0}} [ConnectedSpace X] [IrreducibleSpace U] [ConnectedSpace U]
    (u : U ⟶ binaryProjectiveLine K) [AlgebraicGeometry.IsOpenImmersion u] (g : U ⟶ X) {r : ℕ}
    (σ : EtaleFundamentalGroup X ((curveGeometricGenericPoint K u).map g) →* GL (Fin r) ℤ_[2])
    (hσ : Continuous σ) :
    Nonempty (GenericCurveLocalSystem (S := ZMod 2) (W := Fin r → ZMod 2) K u ((levelRepresentation σ 1).comp
      (curveModelGenericRestriction K u g).toMonoidHom)) := by
  let π := curveModelGenericRestriction K u g
  apply (genericCurveLocalSystem_iff (S := ZMod 2) (W := Fin r → ZMod 2) K u ((levelRepresentation σ 1).comp π.toMonoidHom)).mpr
  constructor
  · intro γ hγ
    have eq : π γ = 1 := by
      change (etaleFundamentalGroupMap g (curveGeometricGenericPoint K u)) ((curveGenericMonodromy K u) γ) = 1
      rw [show (curveGenericMonodromy K u) γ = 1 from hγ, map_one]
    change levelRepresentation σ 1 (π γ) = 1
    rw [eq,map_one]
  · intro v
    exact (isOpen_setOf_levelRepresentation_apply_eq σ hσ 1 v).preimage π.continuous

section Sheaf
open EtaleCompactSections EllipticArtinSchreier
local instance binaryFirstResidueFinite : Finite (κ) := Finite.of_injective _ (e).injective
local instance binaryFirstResidueChar : CharP (κ) 2 := (RingHom.charP_iff (e).toRingHom (e).injective 2).mpr inferInstance
local instance binaryFirstCoeffAlgebra : Algebra (κ) (ZMod 2) := (e).toRingHom.toAlgebra

variable {K : Type} [Field K] {U : Scheme.{0}} [IrreducibleSpace U]
    (u : U ⟶ binaryProjectiveLine K) [IsOpenImmersion u]
    (restriction : GeometricGroup K →* G)

private def firstLevelRestrictedEquiv :
    (extendLattice (κ) (matrixRepresentation (ρ.comp restriction))).Equiv
      (residualRestrictScalars (κ) (S := ZMod 2) (V := Fin r → ZMod 2)
        ((levelRepresentation ρ 1).comp restriction)) := by
  let b := binaryResidueLevelFibre ρ restriction
  let l : (κ ⊗[ℤ_[2]] (Fin r → ℤ_[2])) ≃ₗ[κ] (Fin r → ZMod 2) :=
    { __ := b.toAddEquiv
      map_smul' := fun a v ↦ b.map_smulₛₗ a v }
  exact .mk l (fun g ↦ LinearMap.ext fun v ↦ binaryResidueLevelFibre_action ρ restriction g v)

variable (A : GenericCurveLocalSystem K u (extendLattice (κ) (matrixRepresentation (ρ.comp restriction))))
    (B : GenericCurveLocalSystem (S := ZMod 2) (W := Fin r → ZMod 2) K u
      ((levelRepresentation ρ 1).comp restriction))

/-- On the original geometric open the lisse residue sheaf is the precision-one
monodromy sheaf, with the canonical residue field identification. -/
def binaryResidueFirstSheafIso : A.F ≅ (EtaleLinearHom.restrictCoeff U (e).toRingHom).obj B.F :=
  (restrictSheafIso (κ) B (A.changeRepresentation (firstLevelRestrictedEquiv ρ restriction))).symm

/-- In every degree the comparison identifies compact cohomology over the original
residue field, including the sheaf chosen by generic-point descent. -/
def binaryResidueFirstCompactIso (d : ℕ) :
    (fourierCompactModuleFunctor u (κ) d).obj A.F ≅
      (ModuleCat.restrictScalars (e).toRingHom).obj ((fourierCompactModuleFunctor u (ZMod 2) d).obj B.F) :=
  (fourierCompactModuleFunctor u (κ) d).mapIso (binaryResidueFirstSheafIso ρ u restriction A B) ≪≫
    fourierCompactModule_restrictScalars u (e).toRingHom B.F d

end Sheaf
end DimensionGrowth.Fourier
