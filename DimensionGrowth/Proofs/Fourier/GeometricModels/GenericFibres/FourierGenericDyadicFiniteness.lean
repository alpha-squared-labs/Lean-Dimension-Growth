/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericOrdinaryAmplitude
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseGenericFieldTruncation
public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseImageScalarExtension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.PrimaryDevissage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ModuleSequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.UnderlyingTower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalarsNoncomm
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Binary ordinary-image finiteness implies the same result over all finite
commutative coefficient rings annihilated by a power of two. The kernel of
two and its quotient are constructible on the original source; no local
freeness or geometric stratification is required. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

local notation "D" R:arg f:arg => etaleModuleDirectImage.{0,0} R f
local notation "A" R:arg T:arg => EtaleModules.{0,0} R T
local notation "res" ρ:arg T:arg => etaleModuleRestrictScalars ρ T

private theorem constructible_restrict {R Λ : Type} [CommRing R] [CommRing Λ] [Finite R] [Finite Λ]
    (ρ : R →+* Λ) {T : Scheme.{0}} (F : A Λ T) (c : IsConstructibleEtaleModule Λ F) :
    IsConstructibleEtaleModule R ((res ρ T).obj F) := by
  let B := BigEtaleSite.containing T
  have mem := BigEtaleSite.contains_containing T
  let Z := B.obj T mem
  let := SmallEtale.hasSheafify_moduleCat.{0,0,0} B Z R
  apply (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf R B mem _).mpr
  apply isConstructibleModuleSheaf_restrictScalars_of_isFG.{0,1} B Z ρ _
    _ ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B mem F).mp c)
  intro E hE
  rw [ModuleCat.isFG_iff] at hE ⊢
  have : Finite E := Module.finite_of_finite Λ
  have : Finite ((ModuleCat.restrictScalars ρ).obj E) := inferInstanceAs (Finite E)
  exact Module.Finite.of_finite

private def binaryLiftIso {N : ℕ} [NeZero N] {X : Scheme.{0}} (ρ : ZMod N →+* ZMod 2)
    (F : A (ZMod N) X) (ann : 2 • 𝟙 F = 0) :
    Σ G : A (ZMod 2) X, (res ρ X).obj G ≅ F := by
  let P := (etaleModuleForgetAb.{0,0} (ZMod N) X).obj F
  have zero (U : X.Etaleᵒᵖ) (x : P.obj.obj U) : 2 • x = 0 := by
    exact congrArg (fun h : F ⟶ F ↦ (h.hom.app U).hom x) ann
  let G := zmodSheafOfAnnihilated.{1,0,0} X.smallEtaleTopology 2 P zero
  refine ⟨G,(Stacks.ArtinSchreier.etaleModuleForgetZModFullyFaithful X N).preimageIso ?_⟩
  exact zmodSheafOfAnnihilatedIso.{1,0,0} X.smallEtaleTopology 2 P zero

/-- At a fixed map and a fixed degree, ordinary finiteness for all
constructible binary sheaves implies it over any finite dyadic ring. -/
theorem ordinaryImage_dyadic_of_binary (Λ : Type) [CommRing Λ] [Finite Λ]
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) {X Y : Scheme.{0}} [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) (q : ℕ) (binary : ∀ G : A (ZMod 2) X, IsConstructibleEtaleModule (ZMod 2) G →
      IsConstructibleEtaleModule (ZMod 2) (((D (ZMod 2) f).rightDerived q).obj G))
    (F : A Λ X) (c : IsConstructibleEtaleModule Λ F) :
    IsConstructibleEtaleModule Λ (((D Λ f).rightDerived q).obj F) := by
  let N := 2^(a+1)
  let R := ZMod N
  have hN : (N : Λ) = 0 := by dsimp [N]; rw [pow_succ,Nat.cast_mul,ann,zero_mul]
  let ρ : R →+* Λ := ZMod.castHom (ringChar.dvd hN) Λ
  let π : R →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero a)) _
  let C := IsConstructibleEtaleModule (X := X) R
  let Q := IsConstructibleEtaleModule (X := Y) R
  have : C.IsSerreClass := constructibleSerre R X
  have : Q.IsSerreClass := constructibleSerre R Y
  let H := (D R f).rightDerived q
  have modTwo (L : A R X) (cL : C L) (killed : 2 • 𝟙 L = 0) : Q (H.obj L) := by
    obtain ⟨G,e⟩ := binaryLiftIso π L killed
    have cG := constructible_of_finiteScalarRestriction π G (C.prop_of_iso e.symm cL)
    exact Q.prop_of_iso (etaleModuleRightDerivedDirectImageRestrictScalarsIso π f G q ≪≫ H.mapIso e)
      (constructible_restrict π _ (binary G cG))
  have power (m : ℕ) (L : A R X) (cl : C L) (killed : (2^m : ℕ) • 𝟙 L = 0) : Q (H.obj L) := by
    induction m generalizing L with
    | zero => exact Q.prop_of_isZero (H.map_isZero ((IsZero.iff_id_eq_zero L).mpr (by simpa using killed)))
    | succ m ih =>
      let φ := 2 • 𝟙 L
      let T := kernelQuotientShortComplex φ
      have ex : T.ShortExact := kernelQuotientShortComplex_shortExact φ
      have : Mono T.f := ex.mono_f
      have : Epi T.g := ex.epi_g
      let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D R f)
      exact Q.prop_X₂_of_exact (δ.exact_map ex q)
        (modTwo T.X₁ (C.prop_of_mono T.f cl) (nsmul_id_kernel_eq_zero L 2))
        (ih T.X₃ (C.prop_of_epi T.g cl) (nsmul_id_cokernel_eq_zero L 2 (2^m) (by simpa [pow_succ',Nat.mul_comm] using killed)))
  let L := (res ρ X).obj F
  have killed : (2^a : ℕ) • 𝟙 F = 0 := by
    ext U x
    change (2^a : ℕ) • (x : F.obj.obj U) = 0
    rw [← Nat.cast_smul_eq_nsmul Λ,ann,zero_smul]
  have cL := power a L (constructible_restrict ρ F c)
    (EtaleCompactSections.coefficientAnnihilator_map (res ρ X) killed)
  exact constructible_of_finiteScalarRestriction ρ _
    (Q.prop_of_iso (etaleModuleRightDerivedDirectImageRestrictScalarsIso ρ f F q).symm cL)

variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]

/-- Over any field where binary generic immersion finiteness holds in
all dimensions, all ordinary higher direct images by a separated map of
finite-type schemes are constructible at every finite dyadic ring. -/
theorem separatedOrdinaryImages_dyadic_of_binary
    (binary : ∀ n : ℕ, GenericOrdinaryImagesBelow k (ZMod 2) (n+1))
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) {X Y : Scheme.{0}}
    (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType b] [QuasiCompact b]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (F : A Λ X) (c : IsConstructibleEtaleModule Λ F) (q : ℕ) :
    IsConstructibleEtaleModule Λ (((D Λ f).rightDerived q).obj F) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  obtain ⟨e,le⟩ := exists_sourceDimension_bound (f ≫ b)
  exact ordinaryImage_dyadic_of_binary Λ a ann f q (fun G cG ↦
    separated_directImages_of_genericOrdinaryImagesBelow k (ZMod 2) (binary e) b f
      (le.trans_lt (by exact_mod_cast Nat.lt_succ_self e)) G cG q) F c

/-- The generic immersion theorem at each dimension bound consequently
holds for all finite commutative dyadic coefficient rings. -/
theorem genericOrdinaryImagesBelow_dyadic_of_binary
    (binary : ∀ n : ℕ, GenericOrdinaryImagesBelow k (ZMod 2) (n+1))
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) (n : ℕ) : GenericOrdinaryImagesBelow k Λ n := by
  intro X Y S _ s _ _ b _ _ j _ _ F c _
  have : LocallyOfFiniteType j := IsImmersion.instLocallyOfFiniteType j
  exact ⟨⊤,Set.univ_nonempty,fun q ↦ isConstructibleEtaleModule_etaleModuleInverseImage Λ _ _
    (separatedOrdinaryImages_dyadic_of_binary k Λ binary a ann (b ≫ s) j F c q)⟩

open EllipticArtinSchreier BettiPhaseGraph

/-- All finite levels of the original Artin–Schreier character order satisfy
the generic immersion theorem over any field admitting the binary induction. -/
theorem characterOrderLevel_genericOrdinaryImagesBelow_of_binary
    {K : Type} [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar K ℂ)
    (binary : ∀ n : ℕ, GenericOrdinaryImagesBelow k (ZMod 2) (n+1)) (a n : ℕ) :
    GenericOrdinaryImagesBelow k (characterOrderLevel ι ψ a) n := by
  refine genericOrdinaryImagesBelow_dyadic_of_binary k (characterOrderLevel ι ψ a) binary a ?_ n
  simpa only [map_natCast,map_zero] using congrArg (characterOrderLevelScalar ι ψ a) (ZMod.natCast_self (2^a))

end DimensionGrowth.Fourier
