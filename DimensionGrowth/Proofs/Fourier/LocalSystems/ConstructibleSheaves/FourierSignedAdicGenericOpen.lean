/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFamilyLisseLocus
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicExcisionWeights

/-! Generic local constancy of the whole dyadic compact direct image of
the signed phase, with one open for every ordinary degree and precision.
The arithmetic source and its pullback are the original character-order
lattice and the Artin–Schreier–Kummer coefficient system. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k L A : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
    [CommRing A] [Algebra L A] [Nontrivial A] [ConnectedSpace (Spec (.of A))] [IsNoetherianRing A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (P u : A) (unit : IsUnit u) (two : IsUnit (2:A))
    (x : GeometricPoint (Spec (.of A))) (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
local instance signedAdicGenericAdjoint (n : ℕ) (S T : B.Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring B (ZMod (2^(n+1))) S T g
local instance signedAdicGenericOverSheafify (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property) :
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} B (ZMod (2^(n+1))) T V
local instance signedAdicGenericSheafify (n : ℕ) (T : B.Scheme) :
    HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (2^(n+1)))) :=
  by
    let := SmallEtale.hasSheafify_moduleCat.{0,0,0} B T (ZMod (2^(n+1)))
    infer_instance
local notation "adj₂" => signedAdicGenericAdjoint B
local notation "over₂" => signedAdicGenericOverSheafify B
local notation "sheaf₂" => signedAdicGenericSheafify B
local notation "pull₂" f:arg => @SmallEtale.LAdicSheaf.inverseImage B _ _ f 2 Nat.fact_prime_two (adj₂) (over₂) (sheaf₂) _ _
local notation "shriek₂" f:arg => @LAdicSheaf.higherDirectImageShriek B 2 Nat.fact_prime_two (adj₂) (over₂) (sheaf₂) _ _ _ _ f
local notation "U" => B.obj _ hA
local notation "G" => signedOrderAdicSheaf (L:=L) ι ψ P u unit two x B hA
local instance signedAdicGenericNoetherian : IsNoetherian (B.obj _ hA).obj :=
  inferInstanceAs (IsNoetherian (Spec (.of A)))

/-- The given signed character-order representation gives a locally
constant integral sheaf at every dyadic precision. -/
theorem signedOrderAdic_isLisse : (G).IsLisse := by
  have := additive_canonicalFiniteLocallyConstantAbelianSheafEquivalence B (U) x
  exact representationLAdicSheaf_isLisse B (U) x
    (canonicalFiniteLocallyConstantAbelianSheafEquivalence B (U) x) _ _

/-- A single nonempty open of a nonempty reduced Noetherian base works
for all ordinary degrees and all levels of the compact direct image.
The assertion persists on every smaller open and for every compactification
of the base-changed separated finite-type family. -/
theorem signedOrderAdic_commonGenericOpen (Y : B.Scheme) [IsNoetherian Y.obj] [IsReduced Y.obj]
    [Nonempty Y.obj] (g : (U) ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g)]
    [QuasiCompact (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)] :
    ∃ (V : B.Scheme) (j : V ⟶ Y), IsOpenImmersion (B.inclusion.map j) ∧ Nonempty V.obj ∧
      ∀ (V' U' : B.Scheme) [IsNoetherian V'.obj] [IsNoetherian U'.obj] (v : V' ⟶ V) (a : U' ⟶ (U))
        (g' : U' ⟶ V') [LocallyOfFiniteType (B.inclusion.map g')] [QuasiCompact (B.inclusion.map g')]
        [IsSeparated (B.inclusion.map g')] (compact : CompactificationOf (Over.mk (B.inclusion.map g'))),
        IsOpenImmersion (B.inclusion.map v) →
        IsPullback (B.inclusion.map a) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map (v ≫ j)) →
        ∀ d : ℕ, ((shriek₂ g') compact ((pull₂ a) (G)) d).IsLisse :=
  @LAdicSheaf.higherDirectImageLisseLocusInput_higherDirectImageShriek B 2 (adj₂) (over₂) (sheaf₂) Nat.fact_prime_two (lowerShriekConstructibilityInput B)
    (U) Y _ _ _ g _ _ _ (G) (signedOrderAdic_isLisse (L:=L) ι ψ P u unit two x B hA) inferInstance

/-- Constructibility gives the finite stable images and the Noetherian
next-degree term used to form the compact image on the entire base. -/
theorem signedOrderAdic_shriekCondition (Y : B.Scheme) [IsNoetherian Y.obj] (g : (U) ⟶ Y)
    [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] (compact : CompactificationOf (Over.mk (B.inclusion.map g))) (d : ℕ) :
    @LAdicSheaf.HigherDirectImageShriekCondition B 2 Nat.fact_prime_two (adj₂) (over₂) (sheaf₂) _ _ _ g compact (G) d :=
  @LAdicSheaf.higherDirectImageShriekCondition_of_lowerShriekConstructibilityInput B 2 Nat.fact_prime_two
    (adj₂) (over₂) (sheaf₂) _ _ _ _ g compact _ _ _ (lowerShriekConstructibilityInput B) (G) d

/-- The full dyadic tower of the compact image is the stable-image
tower constructed from the levelwise compact images. -/
@[no_expose] def signedOrderAdic_shriekStableTowerIso (Y : B.Scheme) [IsNoetherian Y.obj] (g : (U) ⟶ Y)
    [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] (compact : CompactificationOf (Over.mk (B.inclusion.map g))) (d : ℕ) :
    letI := (signedOrderAdic_shriekCondition (L:=L) ι ψ P u unit two x B hA Y g compact d).fst
    LAdicSheaf.padicTower B Y 2 ((shriek₂ g) compact (G) d) ≅
      (@LAdicSheaf.lowerShriekTowerLES B 2 Nat.fact_prime_two (adj₂) (over₂) (sheaf₂) _ _ _ g compact (G) d).stableImageTower :=
  @LAdicSheaf.padicTowerHigherDirectImageShriekIso B 2 Nat.fact_prime_two (adj₂) (over₂) (sheaf₂) _ _ _ _ g compact (G) d
    (signedOrderAdic_shriekCondition (L:=L) ι ψ P u unit two x B hA Y g compact d)

variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (hR : schemeSizeBelow B.cutoff (Spec (.of R)))
local notation "Y₀" => Stacks.ArtinSchreier.specObject R B hR

/-- Over an integral affine base, the open can be chosen principal and
inside any prescribed nonempty principal open. The same nonzero equation
works in every ordinary degree for the entire signed dyadic compact image. -/
theorem signedOrderAdic_principalGenericOpen (g : (U) ⟶ (Y₀)) [LocallyOfFiniteType (B.inclusion.map g)]
    [QuasiCompact (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)] (h : R) (nh : h ≠ 0) :
    ∃ f : R, f ≠ 0 ∧ h ∣ f ∧ ∀ (V' U' : B.Scheme) [IsNoetherian V'.obj] [IsNoetherian U'.obj]
      (v : V' ⟶ (Y₀)) (a : U' ⟶ (U)) (g' : U' ⟶ V') [LocallyOfFiniteType (B.inclusion.map g')]
      [QuasiCompact (B.inclusion.map g')] [IsSeparated (B.inclusion.map g')]
      (compact : CompactificationOf (Over.mk (B.inclusion.map g'))),
      IsOpenImmersion (B.inclusion.map v) →
      Set.range (B.inclusion.map v) ⊆ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) →
      IsPullback (B.inclusion.map a) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map v) →
      ∀ d : ℕ, ((shriek₂ g') compact ((pull₂ a) (G)) d).IsLisse :=
  @exists_ne_zero_dvd_forall_isLisse_higherDirectImageShriek B 2 Nat.fact_prime_two (adj₂) (over₂) (sheaf₂) R _ _ _ hR (U) _ g _ _ _ (G)
    (signedOrderAdic_isLisse (L:=L) ι ψ P u unit two x B hA) h nh

section GeometricSource
variable [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
    {T : Type} [CommRing T] [Nontrivial T] [Algebra L T] [IsNoetherian (Spec (.of T))]
    (hT : B.Contains (Spec (.of T))) (φ : A →ₐ[L] T)
local notation "Vₜ" => B.obj _ hT
local notation "aₜ" => (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) : (Vₜ) ⟶ (U))
local notation "O" => ↥(characterOrder ι ψ)
local notation "liftₜ" => sheafCompose (Spec (.of T)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "resₜ" => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) (Spec (.of T))

/-- On an affine geometric base change the diagram used by the actual
adic direct image is the signed trace tower on that chart, through an
isomorphism respecting every transition map. -/
@[no_expose] def signedOrderAdic_inverseImagePhaseTowerIso (odd : ringChar k ≠ 2) :
    LAdicSheaf.padicTower B (Vₜ) 2 ((pull₂ (aₜ)) (G)) ≅
      Deligne.positivePrecision ⋙ orderTraceDiagram ι ψ L (φ P) ⋙ (liftₜ) ⋙
        tensorRight ((liftₜ).obj (KummerSign.signSheaf (φ u)
          (KummerSign.cover_finiteEtale (φ u) (unit.map φ) (by simpa only [map_ofNat] using two.map φ)).1 (O))) ⋙
        (resₜ) := by
  let eu := (KummerSign.cover_finiteEtale u unit two).1
  let ev := (KummerSign.cover_finiteEtale (φ u) (unit.map φ) (by simpa only [map_ofNat] using two.map φ)).1
  exact (@LAdicSheaf.padicTowerInverseImageIso B 2 Nat.fact_prime_two (adj₂) (over₂) (sheaf₂) _ _ _ _ (aₜ) (G)).symm ≪≫
    signedOrderAdic_geometricTowerIso (L:=L) ι ψ P u unit two eu x B hA φ (φ P) (φ u) rfl rfl ev odd

end GeometricSource
end DimensionGrowth.Fourier
