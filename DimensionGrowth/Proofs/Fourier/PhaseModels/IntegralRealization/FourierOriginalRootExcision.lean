/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformClosedPhaseBoundary
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedRootExcision
import StacksFrontier.RingTheory.Smooth.Reduced

/-! Excision along the actual finite étale root equation in the localized
parameter line. Only the two cohomology sheaves of the signed integral on
its principal open remain as hypotheses. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleRestriction_preservesFiniteLimits etaleModuleRestriction_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In the localized phase line the same-root condition identifies
the original principal open with the complement of the closed immersion
of the finite étale root scheme, even for multiple original roots. -/
theorem rootImmersion_complement {S : Type} [CommRing S] {q G : Polynomial S}
    (divides : q ∣ G) {e : ℕ} (power : G ∣ q^e) :
    let X := Spec (.of (Polynomial S))
    let O : X.Opens := PrimeSpectrum.basicOpen G
    Set.range O.ι.base = (Set.range (Spec.map (CommRingCat.ofHom (AdjoinRoot.mk q))).base)ᶜ := by
  intro X O
  rw [Scheme.Opens.range_ι]
  change (PrimeSpectrum.basicOpen G : Set (PrimeSpectrum (Polynomial S))) =
    (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {q}))))ᶜ
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl,range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker,PrimeSpectrum.zeroLocus_span]
  congr 1
  ext x
  simp only [PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
  exact ⟨fun h ↦ x.isPrime.mem_of_pow_mem e (x.asIdeal.mem_of_dvd power h),fun h ↦ x.asIdeal.mem_of_dvd divides h⟩

section Cell
variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (d : Poly K (p+1))
  (h : Poly K p) (live : h ∉ Q.asIdeal) (closed : integralCellClosedRootLisse p n s a θ Q d h)
local notation "R" => Poly K p ⧸ Q.asIdeal
local notation "c₀" => Ideal.Quotient.mk Q.asIdeal h
local notation "S" => Localization.Away (c₀)
local notation "X" => Spec (.of (Polynomial (S)))
local notation "G" => (componentPhaseBoundaryPolynomial Q d).map (algebraMap (R) (S))
local notation "O" => (show (X).Opens from PrimeSpectrum.basicOpen (G))
local notation "baseProjection" => Spec.map (CommRingCat.ofHom (Polynomial.C : S →+* Polynomial (S)))
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "idx" => integralSignedGraphPhaseIndices p n
local notation "π" => integralSignedCellProjection s a (weight) (idx)
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (weight) (weight)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (weight)).1
local notation "J" => integralProjectedCellCompactification p n s a (idx)
local notation "φ" => MvPolynomial.map (σ:=Fin (p+1)) θ
local notation "η" => Polynomial.mapRingHom (algebraMap (R) (S))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "I" Λ:arg k:arg => etaleModuleInverseImage.{0,0} Λ k
variable {W : Scheme.{0}}
  (t : W ⟶ Spec (.of (integralSignedCellRing s (p+n+2) a (integralSignedGraphWeightIndex p n))))
  (g : W ⟶ Spec (.of (Polynomial (Localization.Away (Ideal.Quotient.mk Q.asIdeal h)))))
  (square : IsPullback t g (integralSignedCellProjection s a (integralSignedGraphWeightIndex p n) (integralSignedGraphPhaseIndices p n))
    (Spec.map (CommRingCat.ofHom (phaseRootModelMap (MvPolynomial.map θ) Q
       (Polynomial.mapRingHom (algebraMap _ (Localization.Away (Ideal.Quotient.mk Q.asIdeal h))))))))
  (j : CompactificationOf (Over.mk g)) (C : CompactificationOf (Over.mk
    (Spec.map (CommRingCat.ofHom (Polynomial.C : Localization.Away (Ideal.Quotient.mk Q.asIdeal h) →+* _)))))
  {Λ : Type} [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ] (ρ : ZMod 2 →+* Λ)
  (L : EtaleModules.{0,0} Λ (Spec (.of (Polynomial (Localization.Away (Ideal.Quotient.mk Q.asIdeal h))))))
  (free : IsLocallyFreeEtaleModule Λ L)
local notation "M" => (I Λ t).obj (finiteKummerCoefficient (u) (et) Λ) ⊗ (I Λ g).obj L
local notation "D" => (derivedLowerShriek.{0,0} g j Λ).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj (M))
local notation "openTerm" i:arg => IsFiniteTypeLocallyConstant Λ (Spec (.of (S))).smallEtaleTopology
  ((DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedLowerShriek.{0,0} ((O).ι ≫ baseProjection) (C.restrictOpen (O).ι) Λ).obj
    ((etaleModuleRestriction.{0,0} Λ (O).ι).mapDerivedCategoryPlus.obj (D))))

include live closed square ρ free in
/-- For an actual specialized signed cell on the bounded parameter open,
finite binary scalar extension and an arbitrary locally free phase-line
twist are allowed. Two adjacent degrees on the punctured phase line
suffice for the full final compact integral in degree i. -/
theorem originalSignedCell_integral_of_openRootComplement
    (sameRoots : hasReducedPhaseBoundary (componentPhaseBoundaryPolynomial Q d) (c₀))
    (i : ℤ) (op : openTerm i) (next : openTerm (i+1)) :
    IsFiniteTypeLocallyConstant Λ (Spec (.of (S))).smallEtaleTopology
      ((DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedLowerShriek.{0,0} (baseProjection) C Λ).obj (D))) := by
  obtain ⟨q,mon,sep,div,e,pow⟩ := sameRoots
  let B := AdjoinRoot q
  let v := sp (AdjoinRoot.mk q)
  have : IsClosedImmersion v := IsClosedImmersion.spec_of_surjective _ AdjoinRoot.mk_surjective
  have : IsDomain (S) := Localization.Away.isDomain (fun eq ↦ live (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  have : Algebra.Etale (S) B := mon.etale_adjoinRoot_iff.mpr sep
  have : _root_.IsReduced B := Algebra.isReduced_of_smooth (S) B
  have fin : IsFinite (Spec.algebraMap (S) B) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr mon.finite_adjoinRoot)
  have etale : Etale (Spec.algebraMap (S) B) := (HasRingHomProperty.Spec_iff (P:=@Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  have proj : v ≫ baseProjection = Spec.algebraMap (S) B := by rw [←Spec.map_comp]; rfl
  have : IsFinite (v ≫ baseProjection) := proj ▸ fin
  have : Etale (v ≫ baseProjection) := proj ▸ etale
  have := integralSignedCellProjection_finitePresentation s a (weight) (idx)
  have : LocallyOfFiniteType g := MorphismProperty.of_isPullback (P:=@LocallyOfFiniteType) square inferInstance
  have : IsSeparated g := MorphismProperty.of_isPullback (P:=@IsSeparated) square inferInstance
  have : QuasiCompact g := MorphismProperty.of_isPullback (P:=@QuasiCompact) square inferInstance
  let w := pullback.fst g v
  let f := pullback.snd g v
  let sq : IsPullback w f g v := IsPullback.of_hasPullback g v
  let ψ := (AdjoinRoot.mk q).comp (η)
  have zero : ψ (componentPhaseBoundaryPolynomial Q d) = 0 := AdjoinRoot.mk_eq_zero.mpr div
  have unit : IsUnit (ψ (Polynomial.C (c₀))) := by
    change IsUnit (AdjoinRoot.mk q ((Polynomial.C (c₀)).map (algebraMap (R) (S))))
    rw [Polynomial.map_C]
    exact ((show IsUnit (algebraMap (R) (S) (c₀)) from IsLocalization.Away.algebraMap_isUnit (c₀)).map Polynomial.C).map _
  have comp : v ≫ sp (phaseRootModelMap (φ) Q (η)) = 𝟙 _ ≫ sp (phaseRootModelMap (φ) Q ψ) := by
    rw [Category.id_comp,←Spec.map_comp]
    rfl
  let full := sq.paste_horiz square
  have sq' : IsPullback (w ≫ t) f (π) (𝟙 _ ≫ sp (phaseRootModelMap (φ) Q ψ)) := comp ▸ full
  let sign := (I (ZMod 2) (w ≫ t)).obj (finiteKummerCoefficient (u) (et) (ZMod 2))
  have on (a : ℤ) : IsFiniteTypeLocallyConstant (ZMod 2) _ (PhasePair.relativeCompactCohomology (ZMod 2) f (j.baseChange sq) sign a) := by
    let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (ZMod 2) (Spec (.of B))) a
    let E := (DerivedCategory.Plus.singleFunctor _ 0).obj sign
    let cmp := (derivedLowerShriekCompactificationIsoUniv f ((J).baseChange sq') (j.baseChange sq) (ZMod 2)).app
      ⟨E,isTorsionPlus_of_finite (ZMod 2) _ E⟩
    exact isFiniteTypeLocallyConstant_congr _ _ (H.mapIso cmp)
      (closed B ψ zero unit _ (𝟙 _) _ (w ≫ t) f sq' a)
  exact signedResidualIntegral_of_openAndBinaryRoots ρ (u) (et) t g j v w f sq L free (baseProjection) C (O).ι
    (rootImmersion_complement div pow) i (on _) (on _) op next
end Cell

end DimensionGrowth.Fourier
