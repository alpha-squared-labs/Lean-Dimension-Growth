/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatProjectionConcentration
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-! The shift and coefficient in one step of the compact Künneth
recursion over the finite field itself. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
open Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.PhasePair
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory
  isMonoidal_W_etaleModules hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (ℓ n : ℕ) [Fact ℓ.Prime]
  (ψ : AddChar k (ZMod (ℓ^(n+1)))) (B : BigEtaleSite.{0})
local notation "R" => ZMod (ℓ^(n+1))
local notation "A" m:arg => MvPolynomial (Fin m) k
local notation "f" m:arg => Spec.algebraMap k (A m)
local notation "site" m:arg => schemeSizeBelow_spec_mvPolynomial k B (Fin m)
local notation "D" d:arg => DerivedCategory.Plus.singleFunctor _ d
variable (j : CompactificationOf (Over.mk (affineLineStructureMap k))) (P : k[X]) (pos : 0 < P.natDegree)
  (tame : ¬ringChar k ∣ P.natDegree) (nt : ψ ≠ 1) (aux : ℓ ≠ ringChar k)
  (m : ℕ) (x : GeometricPoint (Spec (.of (MvPolynomial (Fin (m+1)) k)))) (Q : MvPolynomial (Fin m) k)
local notation "π" => coordinateSpec k (tailCoordinates k m)
local notation "tail" => phaseLevelSheaf (R) ψ B (site m) (x.map π) Q
local notation "line" => arithmeticLineCohomology k (R) ψ B j P 1
local notation "total" => phaseLevelSheaf (R) ψ B (site (m+1)) x (firstCoordinate k m P + tailCoordinates k m Q)

include pos tame nt aux in
/-- For arbitrary finite precision and any compactifications, integrating
a separated coordinate shifts the remaining compact image by one. -/
def separatedCompactShift (jg : CompactificationOf (Over.mk (f m)))
    (ja : CompactificationOf (Over.mk (f (m+1)))) (i : ℤ) :
    relativeCompactCohomology (R) (f (m+1)) ja (total) (i+1) ≅
      relativeCompactCohomology (R) (f m) jg ((etaleModuleInverseImage.{0,0} (R) (f m)).obj (line) ⊗ (tail)) i := by
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  have : LocallyOfFiniteType π := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
    (affineCoordinateSquare k m) inferInstance
  have : LocallyOfFiniteType (f m) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have eq : π ≫ (f m) = f (m+1) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (tailCoordinates k m).commutes a))
  revert ja
  rw [← eq]
  intro ja
  let comp := (derivedLowerShriekCompIso (R) π (f m) (j.baseChange (affineCoordinateSquare k m)) jg ja).app
    ⟨(D (0:ℤ)).obj (total), isTorsionPlus_of_finite (R) _ _⟩
  let next := derivedLowerShriek.{0,0} (f m) jg (R)
  let single := separatedCoordinateDerivedSingle k ℓ n ψ B j P pos tame nt aux m x Q
  exact (DerivedCategory.Plus.homologyFunctor _ (i+1)).mapIso (comp ≪≫ next.mapIso single) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso next i 1).app _

include pos tame nt aux in
/-- When the arithmetic line group is locally free the shift factors as
the tail cohomology tensored with that same arithmetic line group. -/
def separatedCompactTensorStep (jg : CompactificationOf (Over.mk (f m)))
    (ja : CompactificationOf (Over.mk (f (m+1)))) (i : ℤ) (free : IsLocallyFreeEtaleModule (R) (line)) :
    relativeCompactCohomology (R) (f (m+1)) ja (total) (i+1) ≅
      relativeCompactCohomology (R) (f m) jg (tail) i ⊗ (line) := by
  let C := (D (0:ℤ)) ⋙ derivedLowerShriek.{0,0} (f m) jg (R) ⋙ DerivedCategory.Plus.homologyFunctor _ i
  exact separatedCompactShift k ℓ n ψ B j P pos tame nt aux m x Q jg ja i ≪≫
    C.mapIso (β_ _ _) ≪≫ relativeCompactTensorIso (R) (f m) jg (tail) (line) free i

end DimensionGrowth.PhasePair
