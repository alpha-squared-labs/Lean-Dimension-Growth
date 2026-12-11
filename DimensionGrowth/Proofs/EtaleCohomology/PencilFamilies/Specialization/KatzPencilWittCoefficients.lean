/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilCoefficientLift
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterLevels
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafBaseChange
import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveCutLevels

/-! The Witt-character tower of the original pencil on the geometric
affine line. Both the direct-image coefficient and the character are
reduced by their given transition maps before taking compact cohomology. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TauCeti
open scoped TensorProduct
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleSpecialization EtaleLinearHom
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r) (i : ℕ)
    {S : Type} [Field S] [Finite S] [CharP S 2] (ψ : AddChar k S)
local notation "Y" => Spec (.of (Polynomial k))
local notation "W" m:arg => wittCharacterLevel S m
local instance (m : ℕ) : Algebra ℤ_[2] (W m) := wittCharacterLevelScalars S m
local notation "θ" m:arg => wittLevelCharacter S m ψ
local notation "h" m:arg => algebraMap ℤ_[2] (W m)
local notation "q" m:arg => wittCharacterReduce S (Nat.le_succ m)
local notation "T" m:arg => (directImageTower 2 P.projection i).obj (op m)
local notation "F" m:arg => P.finiteTwistedSheaf i m (W m) (θ m)
local notation "x" => (Polynomial.X : Polynomial k)
local notation "et" => (ArtinSchreierTwist.finiteEtale_fibre k (Polynomial k) (x)).1

/-- The coefficient transition on the actual tensor sheaves. -/
def wittTwistedTransition (m : ℕ) : F (m+1) ⟶ (restrictCoeff (Y) (q m)).obj (F m) := by
  let v := (directImageTower 2 P.projection i).map (homOfLE m.le_succ).op
  let e := extendCoeffComposite (h (m+1)) (q m) (T (m+1)) ≪≫
    eqToIso (congrArg (fun h₀ ↦ (extendCoeff (Y) h₀).obj (T (m+1))) (wittCharacterReduce_scalars S m.le_succ))
  let char := ArtinSchreierTwist.changeCharacterSheaf (q m) (x) (et) (θ (m+1)) (θ m)
    (fun z ↦ congrArg (fun χ : AddChar k (W m) ↦ χ z) (wittLevelCharacter_reduce S m.le_succ ψ))
  exact (coeffAdj (Y) (q m)).homEquiv _ _ ((extendCoeffTensor (q m) _ _).hom ≫
    ((e.hom ≫ (extendCoeff (Y) (h m)).map v) ⊗ₘ extendSheafMap (q m) char))

variable (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
local notation "base" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "gF" m:arg => (arithmeticPullback (base) (ModuleCat.{0} (W m))).obj (F m)
local notation "j" => parameterLineChart K
local notation "C" m:arg d:arg => (fourierCompactModuleFunctor (j) (W m) d).obj (gF m)

/-- Actual geometric compact groups with the semilinear transition viewed
over the common ring of binary integers. -/
@[expose] def wittTwistedCompactTower (d : ℕ) : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ_[2] :=
  Functor.ofOpSequence (X := fun m ↦ (ModuleCat.restrictScalars (h m)).obj (C m d)) fun m ↦ by
    let A := arithmeticPullback (base) (ModuleCat.{0} (W (m+1)))
    let v := A.map (P.wittTwistedTransition i ψ m) ≫ (fourierPullbackRestrictCoeff (q m) (base)).hom.app (F m)
    let w := (fourierCompactModuleFunctor (j) (W (m+1)) d).map v ≫
      (fourierCompactModule_restrictScalars (j) (q m) (gF m) d).hom
    exact (ModuleCat.restrictScalars (h (m+1))).map w ≫
      (ModuleCat.restrictScalarsComp' (h (m+1)) (q m) (h m) (wittCharacterReduce_scalars S m.le_succ).symm).inv.app (C m d)

end DimensionGrowth.Katz.ProjectivePencil
