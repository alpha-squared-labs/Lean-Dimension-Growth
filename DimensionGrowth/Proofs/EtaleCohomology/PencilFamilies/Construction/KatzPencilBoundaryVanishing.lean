/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilConstantBoundary
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiEquationMultiplier
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineTopLisse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIso

/-! The finite character-order phase has zero absolute compact cohomology
on the actual projective boundary, computed along its affine-line fibres. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Katz.ProjectivePencil
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules HasDerivedCategory.standard
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] {n r : ℕ}
    (P : ProjectivePencil K n r)
local notation "g" => Marmon.projectiveProjection K P.baseForms P.baseDegrees P.baseForms_homogeneous
local notation "pr" => Marmon.fibreBaseProjection (S := Polynomial K) P.baseForms P.baseDegrees P.baseForms_homogeneous
local notation "u" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "t" => (P.boundaryInclusion ≫ P.projection) ≫ (u)
local notation "π" => (g) ≫ Spec.algebraMap k K

omit [Fintype k] in
theorem boundaryParameterSquare : IsPullback (t) (pr) (Spec.algebraMap k (Polynomial k)) (π) :=
  P.boundary_isPullback.flip.paste_horiz (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial k K)

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (m : ℕ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (affineLineStructureMap k)))
local notation "Rₘ" => characterOrderLevel ι ψ m
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₘ) f
local notation "L" => (pb (t)).obj (affineLineArtinSchreierSheaf k (Rₘ) (orderTraceCharacterLevel ι ψ k m) B o)
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0
local notation "sq" => boundaryParameterSquare (k := k) P
local notation "rel" => derivedLowerShriek.{0,0} (pr) (j.baseChange (sq)) (Rₘ)

include odd nt in
theorem boundaryPhase_relative_zero : IsZero ((rel).obj ((sg).obj (L))) := by
  let W := (Over.mk (g)).left
  let G := 𝟙_ (EtaleModules.{0,0} (Rₘ) W)
  have construct := isConstructibleEtaleModule_of_isLocallyFreeEtaleModule (Rₘ) (isLocallyFreeEtaleModule_tensorUnit (Rₘ) W)
  have van := isZero_derivedLowerShriek_inverseImage_tensor_affineLineArtinSchreierSheaf k (Rₘ)
    (orderTraceCharacterLevel ι ψ k m) B o (orderTraceCharacterLevel_sum ι ψ k m nt)
    (orderTraceLevel_cardUnit ι ψ k m odd) j (π) (sq) G (finite_globalSections_inverseImage_of_isConstructible (Rₘ) construct)
  let un : (pb (pr)).obj G ⊗ (L) ≅ (L) :=
    ((Functor.Monoidal.εIso (pb (pr))).symm ⊗ᵢ Iso.refl _) ≪≫ λ_ _
  exact van.of_iso ((rel).mapIso ((sg).mapIso un.symm))

include odd nt j in
/-- All degrees vanish for every proper compactification over K, also
when the fixed base locus is singular or nonreduced. -/
theorem boundaryPhase_compact_zero (M : CompactificationOf (Over.mk ((pr) ≫ (g)))) :
    IsZero ((derivedLowerShriek.{0,0} ((pr) ≫ (g)) M (Rₘ)).obj ((sg).obj (L))) := by
  let b := Marmon.projectiveProjection (Polynomial K)
    (fun i ↦ MvPolynomial.map Polynomial.C (P.baseForms i)) P.baseDegrees (fun i ↦ (P.baseForms_homogeneous i).map _)
  have := QuasiCompact.compactSpace_of_compactSpace b
  have := quasiSeparatedSpace_of_quasiSeparated b
  have := QuasiCompact.compactSpace_of_compactSpace (g)
  have := quasiSeparatedSpace_of_quasiSeparated (g)
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  have : LocallyOfFiniteType (pr) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (sq) this
  have : IsSeparated (pr) := MorphismProperty.of_isPullback (P := @IsSeparated) (sq) inferInstance
  let jg := CompactificationOf.ofProper (g)
  let cmp := (derivedLowerShriekCompIso (Rₘ) (pr) (g) (j.baseChange (sq)) jg M).app
    ⟨(sg).obj (L),isTorsionPlus_of_finite (Rₘ) _ _⟩
  exact ((derivedLowerShriek.{0,0} (g) jg (Rₘ)).map_isZero
    (boundaryPhase_relative_zero P ι ψ m odd nt B o j)).of_iso cmp

end DimensionGrowth.Katz.ProjectivePencil
