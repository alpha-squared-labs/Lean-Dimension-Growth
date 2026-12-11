/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilFiniteTwist
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilWittCoefficients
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
local notation "W" m:arg => wittCharacterLevel S m
local instance (m : ℕ) : Algebra ℤ_[2] (W m) := wittCharacterLevelScalars S m
local notation "θ" m:arg => wittLevelCharacter S m ψ
variable (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
variable [odd : NeZero (2 : K)]
include odd
/-- Every positive Witt precision gives the zero top compact group. -/
theorem finiteTopVanishes.wittTwistedCompactTwo (all : P.finiteTopVanishes) (nt : ψ ≠ 1) (m : ℕ) :
    Subsingleton ((P.wittTwistedCompactTower i ψ K 2).obj (op m)) := by
  have : (Ideal.span ({(2 : W m)} : Set (W m))).IsMaximal := wittCharacterLevel_maximal S m
  have : Finite ((W m) ⧸ Ideal.span ({(2 : W m)} : Set (W m))) :=
    Finite.of_equiv S (wittCharacterLevelResidueEquiv S m).symm.toEquiv
  exact all K (W m) i m (m+1) (wittCharacterLevel_ann S m) (θ m) (wittLevelCharacter_ne_one S m ψ nt)

/-- Taking the inverse limit with the original transitions and inverting
two kills the actual second compact group for the Witt character. -/
theorem finiteTopVanishes.wittTwistedRationalTwo (all : P.finiteTopVanishes) (nt : ψ ≠ 1) :
    Subsingleton (ℚ_[2] ⊗[ℤ_[2]] ↑(limit (P.wittTwistedCompactTower i ψ K 2))) := by
  let L := P.wittTwistedCompactTower i ψ K 2
  have : Subsingleton ↑(limit L) := ⟨fun z w ↦ Concrete.limit_ext L z w fun m ↦
    (all.wittTwistedCompactTwo P i ψ K nt m.unop).elim _ _⟩
  change Subsingleton (ℚ_[2] ⊗[ℤ_[2]] ↑(limit L))
  infer_instance

end DimensionGrowth.Katz.ProjectivePencil
