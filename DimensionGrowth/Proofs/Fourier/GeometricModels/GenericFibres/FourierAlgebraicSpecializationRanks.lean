/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedIntegralFibreRanks
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedParameterStrata
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldMap
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Geometric generic sections of the full signed compact direct image have
all their ranks at a single algebraic parameter in the same stratum. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf TopologicalSpace
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  hasSheafify_etaleModules_fourierKernel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A field-valued point factors, over its unchanged field, through the stratum
containing its image. The immersion identifies the two residual fields. -/
theorem fieldPoint_factors_stratum {B : BigEtaleSite.{0}} {Y : B.Scheme} (s : ConstructibleStratification B Y ⊤)
    {L : Type} [Field L] (h : Spec (.of L) ⟶ Y.obj) :
    ∃ i, ∃ z : Spec (.of L) ⟶ (s.piece i).obj, z ≫ B.inclusion.map (s.inclusion i) = h := by
  obtain ⟨⟨p,σ⟩, rfl⟩ := (Scheme.SpecToEquivOfField L Y.obj).symm.surjective h
  have hp : p ∈ ⋃ i, Set.range (B.inclusion.map (s.inclusion i)).base := by rw [←s.covers];trivial
  obtain ⟨i,x,hx⟩ := Set.mem_iUnion.mp hp
  subst p
  let g : (s.piece i).obj ⟶ Y.obj := B.inclusion.map (s.inclusion i)
  have : IsImmersion g := s.isImmersion i
  have : IsIso (g.residueFieldMap x) := isIso_residueFieldMap_of_isPreimmersion g x
  refine ⟨i, Spec.map (inv (g.residueFieldMap x) ≫ σ) ≫ (s.piece i).obj.fromSpecResidueField x, ?_⟩
  change (_ ≫ _) ≫ g = Spec.map σ ≫ Y.obj.fromSpecResidueField (g x)
  rw [Category.assoc,←g.SpecMap_residueFieldMap_fromSpecResidueField x,←Spec.map_comp_assoc,IsIso.hom_inv_id_assoc]

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
  (B : BigEtaleSite.{0}) (Y : B.Scheme) [CompactSpace Y.obj] [QuasiSeparatedSpace Y.obj]
  (π : Spec (.of A) ⟶ Y.obj) [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π]
  (j : CompactificationOf (Over.mk π))

/-- Original compact rank on an actual geometric section, without any lissity hypothesis. -/
@[no_expose] def geometricSignedFibreRank (ψ : AddChar k ℂ) (z : GeometricPoint Y.obj) (i : ℤ) :=
  multiplierCompactOrderRank ι ψ (pullback.snd π z.hom) (j.baseChange (IsPullback.of_hasPullback π z.hom)) i
    (signedPrecisionDiagram ι ψ u et r ⋙ etaleModuleInverseImage.{0,0} ↥(characterOrder ι ψ) (pullback.fst π z.hom))

/-- For an arbitrary geometric point including a geometric generic matrix,
one point over the geometric constant field has the same ranks for *all*
characters and *all* cohomological degrees of the prescribed signed system. -/
theorem geometricSignedFibreRanks_specialize (hA : B.Contains (Spec (.of A))) (unit : IsUnit u)
    (odd : ringChar k≠2) {K : Type} [Field K] [IsAlgClosed K] (base : Y.obj ⟶ Spec (.of K))
    [LocallyOfFiniteType base] [NoetherianSpace Y.obj] (z : GeometricPoint Y.obj) :
    ∃ a : Spec (.of K) ⟶ Y.obj, a ≫ base = 𝟙 _ ∧ ∀ (ψ : AddChar k ℂ) (i : ℤ),
      geometricSignedFibreRank ι u et r B Y π j ψ z i = geometricSignedFibreRank ι u et r B Y π j ψ ⟨K,a⟩ i := by
  obtain ⟨s,irr,sm,_,locs⟩ := signedOrder_allCharactersStratification ι u et r B Y π j hA unit odd base
  obtain ⟨a,t,ht⟩ := fieldPoint_factors_stratum s z.hom
  let g : (s.piece a).obj ⟶ Y.obj := B.inclusion.map (s.inclusion a)
  let w := g ≫ base
  have : IrreducibleSpace (s.piece a).obj := irr a
  have : Nonempty (s.piece a).obj := ⟨t default⟩
  have : Smooth w := sm a
  have : LocallyOfFiniteType w := ⟨fun {_} hU {_} hV hVU ↦ RingHom.FiniteType.of_finitePresentation (w.smooth_appLE hU hV hVU).finitePresentation⟩
  have : JacobsonSpace (s.piece a).obj := LocallyOfFiniteType.jacobsonSpace w
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (X:=(s.piece a).obj) Set.univ_nonempty isOpen_univ.isLocallyClosed
  let b := pointOfClosedPoint w x hx
  refine ⟨b ≫ g, by simpa only [Category.assoc] using pointOfClosedPoint_comp w x hx, fun ψ i ↦ ?_⟩
  let zg : GeometricPoint (s.piece a).obj := ⟨z.residueField,t⟩
  let bg : GeometricPoint (s.piece a).obj := ⟨K,b⟩
  have matchRanks := signedStratum_fibreOrderRank_eq ι ψ u et r B Y π j (s.piece a) g i (fun n ↦ locs ψ a n i) zg bg
  change geometricSignedFibreRank ι u et r B Y π j ψ (zg.map g) i = geometricSignedFibreRank ι u et r B Y π j ψ (bg.map g) i at matchRanks
  have zEq : zg.map g = z := by
    exact congrArg (fun h ↦ (⟨z.residueField,h⟩ : GeometricPoint Y.obj)) ht
  rwa [zEq] at matchRanks

/-- Uniform inequalities involving any degrees and additive characters can be
tested on algebraic parameters of a finite-type section family. -/
theorem geometricSignedFibreRanks_test_algebraic (hA : B.Contains (Spec (.of A))) (unit : IsUnit u)
    (odd : ringChar k≠2) {K : Type} [Field K] [IsAlgClosed K] (base : Y.obj ⟶ Spec (.of K))
    [LocallyOfFiniteType base] [NoetherianSpace Y.obj] (P : (AddChar k ℂ → ℤ → ℕ) → Prop) :
    (∀ z : GeometricPoint Y.obj,P (fun ψ i ↦ geometricSignedFibreRank ι u et r B Y π j ψ z i)) ↔
      ∀ a : Spec (.of K) ⟶ Y.obj, a ≫ base = 𝟙 _ → P (fun ψ i ↦ geometricSignedFibreRank ι u et r B Y π j ψ ⟨K,a⟩ i) := by
  refine ⟨fun h a _ ↦ h ⟨K,a⟩, fun h z ↦ ?_⟩
  obtain ⟨a,baseEq,ranks⟩ := geometricSignedFibreRanks_specialize ι u et r B Y π j hA unit odd base z
  simpa only [ranks] using h a baseEq

end DimensionGrowth.Fourier
