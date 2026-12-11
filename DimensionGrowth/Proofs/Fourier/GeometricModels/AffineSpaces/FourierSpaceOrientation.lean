/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierRelativeOrientation
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierSpaceCoordinates
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyFreeTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopDirectImageRankOne
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.LowerShriekComposition

/-! Compact integration over affine m-space with a finite locally free input
over the affine base, retaining the original arithmetic orientation. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  etaleModuleInverseImageSheafPullbackMonoidal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
variable (k Λ : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ]
variable (A : Type) [CommRing A] [Algebra k A]
local notation "W" => Spec (.of A)
local notation "V" m => Spec (.of (MvPolynomial (Fin m) A))
local notation "p" m => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))
local notation "π" => Spec.algebraMap k A
local notation "Sh" X => EtaleModules.{0,0} Λ X
local notation "I" f => etaleModuleInverseImage.{0,0} Λ f
local notation "S" n => DerivedCategory.Plus.singleFunctor _ n
variable (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))

/-- m copies of the arithmetic affine-line orientation, acting on a sheaf
over the actual parameter scheme. -/
def orientationTwist : ℕ → (Sh (W)) → (Sh (W))
  | 0, M => M
  | n+1, M => orientationTwist n (((I (π)).obj (affineOrientation k Λ jl)) ⊗ M)

/-- Compact pushforward along an isomorphism recovers the original sheaf in degree zero. -/
theorem isoProjection_single {X Y : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y] (p₀ : X ⟶ Y) [IsIso p₀]
    (j : CompactificationOf (Over.mk p₀)) (M : Sh Y) :
    Nonempty ((derivedLowerShriek.{0,0} p₀ j Λ).obj ((S 0).obj ((I p₀).obj M)) ≅ (S 0).obj M) := by
  let N := (I p₀).obj M
  let K := (S 0).obj N
  let D := etaleModuleDirectImage.{0,0} Λ p₀
  let e := (isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso p₀ j (CompactificationOf.ofProper p₀) Λ)).app K
  have : UniversalHomeomorphism p₀ := (universalHomeomorphism_iff_integral_universallyInjective_surjective p₀).mpr ⟨inferInstance,inferInstance,⟨(Scheme.homeoOfIso (asIso p₀)).surjective⟩⟩
  have := isEquivalence_etaleModuleDirectImage_of_universalHomeomorphism.{0,0} Λ p₀
  have := (etaleModuleInverseImageAdj.{0,0} Λ p₀).isEquivalence_left_of_isEquivalence_right
  let u := (etaleModuleInverseImageAdj.{0,0} Λ p₀).unit.app M
  have : IsIso u := by dsimp [u]; infer_instance
  exact ⟨e ≪≫ (derivedLowerShriekOfProperIso Λ p₀).app K ≪≫
    ((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso D 0).app N).symm ≪≫
    (S 0).mapIso (asIso u).symm⟩

/-- The compact direct image of the pulled-back finite locally free sheaf
on affine m-space is concentrated in degree 2m, with its m arithmetic
orientation twists on the given base. -/
theorem vectorSpace_orientation (unit : IsUnit (Fintype.card k : Λ)) (m : ℕ)
    (j : CompactificationOf (Over.mk (p m))) (M : Sh (W)) (free : IsLocallyFreeEtaleModule Λ M) :
    Nonempty ((derivedLowerShriek.{0,0} (p m) j Λ).obj ((S 0).obj ((I (p m)).obj M)) ≅
      (S (2*(m:ℤ))).obj (orientationTwist k Λ A jl m M)) := by
  induction m generalizing M with
  | zero =>
    simpa only [Nat.cast_zero,mul_zero,orientationTwist] using isoProjection_single Λ (p 0) j M
  | succ m ih =>
    obtain ⟨g,t,sq,comp⟩ := vectorSuccessor_line k A m
    let p₀ := (p m)
    have : LocallyOfFiniteType p₀ := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    have : QuasiCompact p₀ := quasiCompact_of_compactSpace p₀
    have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
    have : LocallyOfFiniteType g := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
    have : IsSeparated g := MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
    let jp : CompactificationOf (Over.mk p₀) := IsCofiltered.nonempty.some
    let H := derivedLowerShriek.{0,0} p₀ jp Λ
    let O := affineOrientation k Λ jl
    let N := (I (π)).obj O ⊗ M
    have freeO : IsLocallyFreeEtaleModule Λ O := isLocallyFreeEtaleModule_homology_two_derivedLowerShriek_tensorUnit k Λ unit jl
    have freeN : IsLocallyFreeEtaleModule Λ N := isLocallyFreeEtaleModule_tensor Λ
      (isLocallyFreeEtaleModule_inverseImage Λ (π) freeO) free
    let K := (S 0).obj ((I (p (m+1))).obj M)
    have factor (r : (V (m+1)) ⟶ (W)) (hr : r = g ≫ p₀) (jr : CompactificationOf (Over.mk r)) :
        (derivedLowerShriek.{0,0} r jr Λ).obj K ≅ H.obj ((derivedLowerShriek.{0,0} g (jl.baseChange sq) Λ).obj K) := by
      subst r
      exact (isoOfIsTorsionPlusι (derivedLowerShriekCompIso Λ g p₀ (jl.baseChange sq) jp jr)).app K
    let source : (I (p (m+1))).obj M ≅ (I g).obj ((I p₀).obj M) :=
      eqToIso (by rw [comp]) ≪≫ (etaleModuleInverseImageCompIso Λ g p₀).app M
    let line := (relativeLine_orientation k Λ unit jl (p₀ ≫ (π)) t g sq ((I p₀).obj M)
      (isLocallyFreeEtaleModule_inverseImage Λ p₀ free)).some
    let twist : (I (p₀ ≫ (π))).obj O ⊗ (I p₀).obj M ≅ (I p₀).obj N :=
      (((etaleModuleInverseImageCompIso Λ p₀ (π)).app O) ⊗ᵢ Iso.refl _) ≪≫ (Functor.Monoidal.μIso (I p₀) _ _)
    let v := ((DerivedCategory.Plus.singleFunctors (Sh (V m))).shiftIso (-2) 2 0 (by omega)).app ((I p₀).obj N)
    let step := H.mapIso ((derivedLowerShriek.{0,0} g (jl.baseChange sq) Λ).mapIso ((S 0).mapIso source) ≪≫
      line ≪≫ (S 2).mapIso twist ≪≫ v.symm) ≪≫ (H.commShiftIso (-2:ℤ)).app _
    let h := (ih jp N freeN).some
    let last := ((DerivedCategory.Plus.singleFunctors (Sh (W))).shiftIso (-2) (2*((m+1:ℕ):ℤ)) (2*(m:ℤ)) (by push_cast; omega)).app (orientationTwist k Λ A jl m N)
    exact ⟨factor _ comp.symm j ≪≫ step ≪≫ (shiftFunctor _ (-2:ℤ)).mapIso h ≪≫ last⟩

end DimensionGrowth.Fourier
