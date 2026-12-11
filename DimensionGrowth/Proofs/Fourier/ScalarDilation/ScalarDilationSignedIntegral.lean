/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationMarkedTorsor
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalRootTorsor
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCellDirectImage

/-! Compact integration over the whole line with a varying invertible
linear phase. The bounds on the binary direct images are imposed before
the additive twist, on the punctured line and its actual closed complement. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleRestriction_preservesFiniteLimits etaleModuleRestriction_preservesFiniteColimits
  hasSheafify_etaleModules_fourierKernel
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (k K : Type) [Field k] [Fintype k] [Field K] {S : Type} [CommRing S] [IsDomain S]
  [Algebra K S] [Algebra.Smooth K S] [Algebra k S] (a : Sˣ) (G q : S[X])
  {A : Type} [CommRing A] (u : A) (et : Algebra.Etale A (KummerSign.Cover u))
local notation "line" => Spec (.of (S[X]))
local notation "B₀" => Spec (.of S)
local notation "p₀" => Spec.algebraMap S (S[X])
local notation "O₀" => (show (line).Opens from PrimeSpectrum.basicOpen G)
local notation "v" => Spec.map (CommRingCat.ofHom (AdjoinRoot.mk q))
local notation "r" => (C (a:S)*Polynomial.X)
local notation "I" R:arg s:arg => etaleModuleInverseImage.{0,0} R s

variable {W : Scheme.{0}} (t : W ⟶ Spec (.of A)) (g : W ⟶ Spec (.of (Polynomial S)))
  [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
  (j : CompactificationOf (Over.mk g)) (C₀ : CompactificationOf (Over.mk (Spec.algebraMap S (Polynomial S))))
  {Λ : Type} [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ] (ρ : ZMod 2 →+* Λ) (χ : AddChar k Λ)
  (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "sgn" R:arg => (I R t).obj (finiteKummerCoefficient u et R)
local notation "L" => affineFourierPhase k Λ χ B o (r)
local notation "F" i:arg => PhasePair.relativeCompactCohomology (ZMod 2) g j (sgn (ZMod 2)) i
local notation "H" T:arg i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ T) i
local notation "M" => (sgn Λ) ⊗ (I Λ g).obj (L)

include K ρ in
/-- All finite binary coefficient algebras and all arithmetic characters
are allowed, with one geometric marking and the same untwisted binary
stalk bound over the nonzero scalar scheme. -/
theorem scaledSignedIntegral_lisse (mon : q.Monic) (sep : q.Separable) (div : q ∣ G) {n : ℕ}
    (pow : G ∣ q^n) (odd : ringChar k ≠ 2)
    (op : ∀ i : ℤ, IsFiniteTypeLocallyConstant (ZMod 2) (O₀).toScheme.smallEtaleTopology
      ((I (ZMod 2) (O₀).ι).obj (F i)))
    (bound : ∀ i : ℤ, ∀ x : GeometricPoint (O₀).toScheme, Nat.card
      (binaryCompactStalk x ((I (ZMod 2) (O₀).ι).obj (F i))) < ringChar k)
    (closed : ∀ i : ℤ, IsFiniteTypeLocallyConstant (ZMod 2) (Spec (.of (AdjoinRoot q))).smallEtaleTopology
      ((I (ZMod 2) (v)).obj (F i))) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ (B₀).smallEtaleTopology ((H (B₀) i).obj
      ((derivedLowerShriek.{0,0} (p₀) C₀ Λ).obj ((derivedLowerShriek.{0,0} g j Λ).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (M))))) := by
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  have : TopologicalSpace.NoetherianSpace (line) := inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum (S[X])))
  have : TopologicalSpace.NoetherianSpace (O₀).toScheme := (O₀).ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact (O₀).ι := quasiCompact_of_noetherianSpace_source _
  have : LocallyOfFiniteType (p₀) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr
    (inferInstanceAs (Algebra.FiniteType S (S[X]))))
  let c := coverHom k (S[X]) (r)
  let V : Scheme.{0} := pullback c (O₀).ι
  obtain ⟨conn,model⟩ := scaledLinearTorsor_markedModel k K a G q mon sep div pow
  let x := V.algClosedPoint (Classical.choice conn.toNonempty)
  let layers := binaryTorsorLayers_of_markedCurveModel k (r) (O₀).ι g j ((O₀).ι ≫ (p₀))
    (sgn (ZMod 2)) odd model x op (fun d ↦ bound d (x.map (pullback.snd c (O₀).ι)))
  have twisted := untwistedKummerTorsorLayers_of_binary k ρ (r) (O₀).ι g j ((O₀).ι ≫ (p₀)) u et t layers
  have openRows := residualProjectedLisse_of_canonicalTorsor (U := (O₀).toScheme) (S := (B₀)) (W := W)
    k Λ χ B o (r) (O₀).ι g j ((O₀).ι ≫ (p₀)) (C₀.restrictOpen (O₀).ι) (sgn Λ) ρ odd twisted
  let D := AdjoinRoot q
  have : IsClosedImmersion (v) := IsClosedImmersion.spec_of_surjective _ AdjoinRoot.mk_surjective
  have : Algebra.Etale S D := mon.etale_adjoinRoot_iff.mpr sep
  have pr : (v) ≫ (p₀) = Spec.algebraMap S D := by rw [Spec.algebraMap,←Spec.map_comp]; rfl
  have : IsFinite ((v) ≫ (p₀)) := pr ▸ (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr mon.finite_adjoinRoot)
  have : Etale ((v) ≫ (p₀)) := pr ▸ (HasRingHomProperty.Spec_iff (P:=@Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let w := pullback.fst g (v)
  let f := pullback.snd g (v)
  let sq := IsPullback.of_hasPullback g (v)
  have root (d : ℤ) : IsFiniteTypeLocallyConstant (ZMod 2) _ (PhasePair.relativeCompactCohomology (ZMod 2)
      f (j.baseChange sq) ((I (ZMod 2) (w ≫ t)).obj (finiteKummerCoefficient u et (ZMod 2))) d) := by
    let Φ := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} f (j.baseChange sq) (ZMod 2) ⋙
      DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (ZMod 2) (Spec (.of D))) d
    let e := Φ.mapIso (etaleModuleInverseImageCompObjIso (ZMod 2) w t (finiteKummerCoefficient u et (ZMod 2))) ≪≫
      PhasePair.relativeCompactBaseChangeIso (ZMod 2) j sq (sgn (ZMod 2)) d
    exact isFiniteTypeLocallyConstant_congr _ _ e.symm (closed d)
  have free : IsLocallyFreeEtaleModule Λ (L) := isLocallyFreeEtaleModule_inverseImage Λ
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (r)).toRingHom))
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ χ B o)
  exact signedResidualIntegral_of_openAndBinaryRoots ρ u et t g j (v) w f sq (L) free (p₀) C₀ (O₀).ι
    (rootImmersion_complement div pow) i (root _) (root _) (openRows _) (openRows _)

end DimensionGrowth.Fourier
