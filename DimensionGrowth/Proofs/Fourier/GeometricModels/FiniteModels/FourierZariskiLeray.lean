/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierZariskiHigherDirectImage
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierZariskiRestrictionFunctor
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierZariskiAffineRestriction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierCompositeCohomology
import StacksFrontier.CategoryTheory.Sites.GlobalSections.DerivedGlobalSectionsCohomology

/-! The ordinary geometric dimension bound in `Claim.fourierSupport`, via Zariski cohomology
and affine étale cohomology.  The Zariski contribution is bounded by the
Krull dimension, independently of the number of affines in a cover. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{1}
variable (X : Scheme.{0})
local notation "J" => Opens.grothendieckTopology X
local notation "K" => X.smallEtaleTopology
local instance : EnoughInjectives (Sheaf K Ab) :=
  Sheaf.enoughInjectives_of_small.{1,1,0,1,2} _ _
local instance : HasSheafify (J) Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,0} _
local instance : EnoughInjectives (Sheaf (J) Ab) :=
  (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} (J) Ab).enoughInjectives
local instance : HasExt.{1} (Sheaf (J) Ab) := hasExt_of_enoughInjectives.{1} _

/-- The Zariski and affine étale bounds add in the change-of-topology
spectral sequence for one abelian sheaf. -/
theorem fourierEtaleCohomology_zero_of_zariskiAffineSections (d s : ℕ)
    (zariski : ∀ (G : Sheaf (J) Ab) q, d < q → Subsingleton (Sheaf.H.{1} G q))
    (F : Sheaf K Ab)
    (affine : ∀ (U : X.Opens), IsAffineOpen U → ∀ q, s < q →
      IsZero (((fourierZariskiAffineSections X U).rightDerived q).obj F))
    (n : ℕ) (high : d+s < n) : Subsingleton (Sheaf.H.{1} F n) := by
  let ε := fourierEtaleToZariski X
  let Γ := Sheaf.Γ (J) Ab
  have : ε.PreservesInjectiveObjects := fourierZariskiRestriction_preservesInjectives X
  have van : IsZero (((ε ⋙ Γ).rightDerived n).obj F) := by
    apply fourierCompositeCohomology_zero
    intro q hq
    by_cases lo : q ≤ s
    · apply (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{1,0,0} (J) _ _).mp
      exact zariski _ _ (by omega)
    · apply (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{1,0,0} (J) _ _).mp
      have hz := fourierZariskiHigherImage_zero X F q (fun U aff ↦ affine U aff q (by omega))
      exact AddCommGrpCat.subsingleton_of_isZero
        ((Abelian.extFunctorObj.{1} _ (n-q)).map_isZero hz)
  apply (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0,0,1} (K) F n).mpr
  exact van.of_iso ((Functor.rightDerivedIsoOfNatIso (fourierZariskiRestriction_Γ X) n).app F).symm

end DimensionGrowth
