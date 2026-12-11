/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerversePrincipalBoundary
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnboundedExactness
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedSquareTransComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.HigherDirectImageTorsionDevissage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Degree-one constructibility on arbitrary dense opens of affine space.
Finite étale pushforward is exact, so the entire local-system condition
is equivalent to a constant-coefficient test on finite covers of the open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (Λ : Type) [CommRing Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "C₀" X:arg => constantSheaf (Scheme.smallEtaleTopology X) (ModuleCat.{1} Λ)

/-- For a finite morphism followed by any morphism, the higher direct
images of the composite are the higher direct images of the finite pushforward. -/
def finitePrefix_rightDerivedDirectImageIso {S X Y : Scheme.{0}} (v : S ⟶ X) [IsFinite v]
    (j : X ⟶ Y) (M : EtaleModules.{0,0} Λ S) (q : ℕ) :
    ((D (v ≫ j)).rightDerived q).obj M ≅ ((D j).rightDerived q).obj ((D v).obj M) := by
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ Y) q
  let A := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ S) 0
  let e := (D v).rightDerivedFunctorPlusObjSingleIso M
  exact (Stacks.DerivedIndexing.rightDerivedIso (D (v ≫ j)) q).app M ≪≫
    H.mapIso ((etaleModuleDerivedDirectImageComp.{0,0} Λ v j _ rfl).app (A.obj M)) ≪≫
    H.mapIso ((D j).rightDerivedFunctorPlus.mapIso e) ≪≫
    ((Stacks.DerivedIndexing.rightDerivedIso (D j) q).app ((D v).obj M)).symm

variable [Finite Λ] (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))

/-- On any nonempty open, arbitrary finite monodromy is equivalent to
testing constant sheaves after all finite étale covers, including when the
cover ramifies on the boundary of the ambient affine space. -/
theorem vectorOpen_firstDirectImage_iff_finiteCovers (W : (V).Opens) (ne : (W : Set (V)).Nonempty) :
    (∀ L : EtaleModules.{0,0} Λ W.toScheme,
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.toScheme.smallEtaleTopology L →
      IsConstructibleEtaleModule Λ (((D W.ι).rightDerived 1).obj L)) ↔
    (∀ (S : Scheme.{0}) (v : S ⟶ W.toScheme) [IsFinite v] [Etale v] [Surjective v]
      (M : ModuleCat.{1} Λ), Module.Finite Λ M →
      IsConstructibleEtaleModule Λ (((D (v ≫ W.ι)).rightDerived 1).obj ((C₀ S).obj M))) := by
  let Q := IsConstructibleEtaleModule (X := (V)) Λ
  have : Q.IsSerreClass := constructibleSerre Λ (V)
  constructor
  · intro fin S v _ _ _ M fg
    let L := (C₀ W.toScheme).obj M
    have lc := isFiniteTypeLocallyConstant_directImage_inverseImage Λ v L
      (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ M fg)
    let e := (D v).mapIso ((etaleModuleInverseImageConstantIso.{0,0} Λ v).app M)
    exact Q.prop_of_iso ((finitePrefix_rightDerivedDirectImageIso Λ v W.ι _ 1 ≪≫
      ((D W.ι).rightDerived 1).mapIso e.symm).symm) (fin _ lc)
  · intro cov L ls
    have : Nonempty W.toScheme := ne.to_subtype
    have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
    have : IsNormal (V) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
    have : IsNormal W.toScheme := isNormal_of_smooth W.ι
    obtain ⟨T,ft,nt,M,fg,⟨triv⟩⟩ := exists_finiteEtale_trivialization
      (isGeometricallyUnibranch_of_isNormal (X := W.toScheme)) ls
    let v : T.left ⟶ W.toScheme := T.hom
    have : IsFinite v := ft
    have : Etale v := T.prop
    have : Surjective v := ⟨by rw [← Set.range_eq_univ]
                               exact IsClopen.eq_univ ⟨v.isClosedMap.isClosed_range,v.isOpenMap.isOpen_range⟩
                                 (Set.range_nonempty _)⟩
    let u := (etaleModuleInverseImageAdj.{0,0} Λ v).unit.app L
    have : Mono u := mono_etaleModuleInverseImageAdj_unit_app Λ v L
    let S := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
    have ex : S.ShortExact := ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u)⟩
    have lc := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ Λ u ls
      (isFiniteTypeLocallyConstant_directImage_inverseImage Λ v L ls)
    let E := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D W.ι)
    apply Q.prop_X₂_of_exact (E.exact_δ₂ ex 0)
    · exact Q.prop_of_iso ((D W.ι).rightDerivedZeroIsoSelf.app S.X₃).symm
        (vectorLisse_denseDirectImage_constructible k m Λ W ne _ lc)
    · let e := (D v).mapIso (etaleModuleInverseImageIsoConstantOfOverPullback T Λ L M triv)
      exact Q.prop_of_iso (finitePrefix_rightDerivedDirectImageIso Λ v W.ι _ 1 ≪≫
        ((D W.ι).rightDerived 1).mapIso e.symm) (cov T.left v M fg)

end DimensionGrowth.Fourier
