/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionGraphRankBounds
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionGraphCompactRanks
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks

/-! The section of the actual derived direct image on a geometric parameter
point is its compact fibre. All degrees can therefore be tested algebraically. -/
@[expose] public noncomputable section
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
  (B : BigEtaleSite.{0}) (Y : B.Scheme) (π : Spec (.of A) ⟶ Y.obj)
  [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π] (j : CompactificationOf (Over.mk π))

private theorem rankTransport (ψ : AddChar k ℂ) {V : Scheme.{0}} {K : Type} [Field K]
    (f h : V ⟶ Spec (.of K)) (eq : f=h) (c : CompactificationOf (Over.mk h)) :
    ∃ d : CompactificationOf (Over.mk f), ∀ i T,
      multiplierCompactOrderRank ι ψ f d i T = multiplierCompactOrderRank ι ψ h c i T := by subst h; exact ⟨c, fun _ _ ↦ rfl⟩

local notation "pt" K:arg => (𝟙 (Spec (.of K)))

/-- Compact hypercohomology on the geometric parameter point, using any
compactification of the identity and the canonical fibre compactification. -/
theorem signedDirectImagePointRank_eq_geometricFibre (ψ : AddChar k ℂ) (z : GeometricPoint Y.obj)
    (jp : CompactificationOf (Over.mk (pt z.residueField))) (i : ℤ) :
    signedDirectImageSectionRank ι ψ r u et π j z.hom (pt z.residueField) jp i =
      geometricSignedFibreRank ι u et r B Y π j ψ z i := by
  let q := pullback.snd π z.hom
  let sq := IsPullback.of_hasPullback π z.hom
  have : IsSeparated q := MorphismProperty.pullback_snd _ _ ‹IsSeparated π›
  have : QuasiCompact q := MorphismProperty.pullback_snd _ _ ‹QuasiCompact π›
  have : LocallyOfFinitePresentation q := MorphismProperty.pullback_snd _ _ ‹LocallyOfFinitePresentation π›
  have : LocallyOfFiniteType q := ⟨fun {_} hU {_} hV hVU ↦ RingHom.FiniteType.of_finitePresentation (q.finitePresentation_appLE hU hV hVU)⟩
  have : CompactSpace (pullback π z.hom : Scheme.{0}) := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparated q := IsSeparated.instQuasiSeparated q
  have : QuasiSeparatedSpace (pullback π z.hom : Scheme.{0}) := quasiSeparatedSpace_of_quasiSeparated q
  obtain ⟨c,eq⟩ := rankTransport ι ψ (q ≫ 𝟙 _) q (Category.comp_id q) (j.baseChange sq)
  exact (signedSection_directImageRank (pt z.residueField) jp c ι ψ u et r j sq i).trans (eq i _)

variable [CompactSpace Y.obj] [QuasiSeparatedSpace Y.obj]
/-- A bound on the actual compact direct-image section over each point of the
algebraic constant field holds also for all geometric points, simultaneously
for every degree and additive character. -/
theorem geometricDirectImagePointRanks_of_algebraic (hA : B.Contains (Spec (.of A))) (unit : IsUnit u)
    (odd : ringChar k≠2) {K : Type} [Field K] [IsAlgClosed K] (base : Y.obj ⟶ Spec (.of K))
    [LocallyOfFiniteType base] [NoetherianSpace Y.obj] (P : (AddChar k ℂ → ℤ → ℕ) → Prop)
    (jp : CompactificationOf (Over.mk (pt K)))
    (bound : ∀ a : Spec (.of K) ⟶ Y.obj, a ≫ base = 𝟙 _ →
      P (fun ψ i ↦ signedDirectImageSectionRank ι ψ r u et π j a (pt K) jp i))
    (z : GeometricPoint Y.obj) (jz : CompactificationOf (Over.mk (pt z.residueField))) :
    P (fun ψ i ↦ signedDirectImageSectionRank ι ψ r u et π j z.hom (pt z.residueField) jz i) := by
  obtain ⟨a,fac,h⟩ := geometricSignedFibreRanks_specialize ι u et r B Y π j hA unit odd base z
  have eq (ψ : AddChar k ℂ) (i : ℤ) := (signedDirectImagePointRank_eq_geometricFibre ι u et r B Y π j ψ z jz i).trans
    ((h ψ i).trans (signedDirectImagePointRank_eq_geometricFibre ι u et r B Y π j ψ ⟨K,a⟩ jp i).symm)
  simpa only [eq] using bound a fac

end DimensionGrowth.Fourier
