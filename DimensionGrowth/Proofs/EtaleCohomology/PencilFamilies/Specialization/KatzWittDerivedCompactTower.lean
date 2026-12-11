/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzPencilCompactFiniteness
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityFreeChartCompactification
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDerivedComparison

/-! The actual geometric Witt coefficient diagram and its derived compact sections
on the projective compactification of the parameter line. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleLinearHom EtaleSpecialization
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r) (i : ℕ)
    {S : Type} [Field S] [Finite S] [CharP S 2] (ψ : AddChar k S)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
local notation "Y" => Spec (.of (Polynomial K))
local notation "W" m:arg => wittCharacterLevel S m
local instance (m : ℕ) : Algebra ℤ_[2] (W m) := wittCharacterLevelScalars S m
local notation "h" m:arg => algebraMap ℤ_[2] (W m)
local notation "q" m:arg => wittCharacterReduce S (Nat.le_succ m)
local notation "F" m:arg => P.finiteTwistedSheaf i m (W m) (wittLevelCharacter S m ψ)
local notation "base" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "gF" m:arg => (arithmeticPullback (base) (ModuleCat.{0} (W m))).obj (F m)
local notation "p" => Spec.algebraMap K (Polynomial K)
local notation "J" => EndpointOrthogonality.stacksCompactification (EndpointOrthogonality.polynomialLineCompactification K)

/-- Both factors in the tensor sheaf use their geometric reduction map. -/
@[expose] def geometricWittSheafDiagram : ℕᵒᵖ ⥤ ModSheaf (Y) ℤ_[2] :=
  Functor.ofOpSequence (X := fun m ↦ (restrictCoeff (Y) (h m)).obj (gF m)) fun m ↦ by
    let A := arithmeticPullback (base) (ModuleCat.{0} (W (m+1)))
    let v := A.map (P.wittTwistedTransition i ψ m) ≫ (fourierPullbackRestrictCoeff (q m) (base)).hom.app (F m)
    exact restrictTriangleMap (q m) v (h (m+1)) (h m) (wittCharacterReduce_scalars S m.le_succ)

/-- Derived compact sections level by level over the common ring of binary integers. -/
@[expose] def wittDerivedCompactTower : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{1} ℤ_[2]) :=
  P.geometricWittSheafDiagram i ψ K ⋙ EndpointOrthogonality.liftedSingle ℤ_[2] (Y) ⋙
    compactlySupportedCohomology.{0,0} K (p) (J) ℤ_[2] ⋙ DerivedCategory.Plus.ι

/-- The geometric finite-level groups of the pencil compute the cohomology
of the corresponding derived compact sections. -/
def wittCompactLevelDerivedEquiv (d m : ℕ) :
    ↑((P.wittTwistedCompactTower i ψ K d).obj (op m)) ≃+
      ↑((DerivedCategory.homologyFunctor (ModuleCat.{1} ℤ_[2]) (d : ℤ)).obj
        ((P.wittDerivedCompactTower i ψ K).obj (op m))) := by
  let e := fourierCompactModule_restrictScalars (parameterLineChart K) (h m) (gF m) d
  exact e.symm.toLinearEquiv.toAddEquiv.trans (EtaleSiteComparison.compactCohomologyDerivedEquiv
    ℤ_[2] K (p) (J) ((restrictCoeff (Y) (h m)).obj (gF m)) d)

end DimensionGrowth.Katz.ProjectivePencil
