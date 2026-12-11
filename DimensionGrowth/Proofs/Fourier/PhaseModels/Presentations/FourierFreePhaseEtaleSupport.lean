/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralFreePhaseCut
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierBaseCoefficient

/-! Compact images of phases linear in free variables when the common
zero scheme of the slopes is finite étale over the parameter chart.
The top Tate factor is retained over finite fields. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier.ClosedIncidence
open BettiPhaseGraph EllipticArtinSchreier EndpointOrthogonality
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel

local notation "Mod" R:arg X:arg => EtaleModules.{0,0} R X
local notation "base" S:arg => Spec (CommRingCat.of S)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "single" d:arg => DerivedCategory.Plus.singleFunctor _ d

private theorem free_to_lisse {X : Scheme.{0}} {R : Type} [CommRing R] {M : Mod R X}
    (h : IsLocallyFreeEtaleModule R M) : IsFiniteTypeLocallyConstant R X.smallEtaleTopology M := by
  intro U
  obtain ⟨I,V,f,cover,loc⟩ := h U
  refine ⟨I,V,f,cover,fun i ↦ ?_⟩
  obtain ⟨E,e,iso⟩ := loc i
  exact ⟨E,e.2,iso⟩

private theorem topTwist_free {X : Scheme.{0}} {R : Type} [CommRing R] {T : Mod R X}
    (free : IsLocallyFreeEtaleModule R T) (r : ℕ) (G : Mod R X) (hG : IsLocallyFreeEtaleModule R G) :
    IsLocallyFreeEtaleModule R (multiplierTopTwist T r G) := by
  induction r generalizing G with
  | zero => exact hG
  | succ r ih => exact ih (T ⊗ G) (isLocallyFreeEtaleModule_tensor R free hG)

section Compact
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (n : ℕ) (S : CommAlgCat.{0} L)
    (r : ℕ) (a : Fin r → S) (b : S)
local notation "Rₙ" => characterOrderLevel ι ψ n
local notation "π" => multiplierSpec (multiplierGround S r)
local notation "i" => multiplierSpec (multiplierZeroMap r S a)
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₙ) f
local notation "P" => multiplierLinearPhase r a b
local notation "χ" => orderTraceCharacterLevel ι ψ L n

/-- For each original character at each finite precision, the genuine
compact cohomology over the chart is lisse in degree twice the number of
free coordinates and vanishes in every other degree. -/
theorem freePhase_finiteEtale_lisse (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    {W : Scheme.{0}} [CompactSpace W] [QuasiSeparatedSpace W]
    (g : (base S) ⟶ W) [IsSeparated g] [LocallyOfFiniteType g]
    [IsFinite ((i) ≫ g)] [Etale ((i) ≫ g)] (j : CompactificationOf (Over.mk ((π) ≫ g)))
    (G : Mod (Rₙ) (base S)) (free : IsLocallyFreeEtaleModule (Rₙ) G) :
    let M := (pb (π)).obj G ⊗ projectMultiplierPhase (χ) (P)
    let H := fun q => (multiplierCompactDegree (Rₙ) ((π) ≫ g) j q).obj M
    IsFiniteTypeLocallyConstant (Rₙ) W.smallEtaleTopology (H (2*(r:ℤ))) ∧
      ∀ q : ℤ, q ≠ 2*(r:ℤ) → IsZero (H q) := by
  intro M H
  let B := BigEtaleSite.ofSet ({base (Polynomial L)} : Set Scheme.{0})
  obtain ⟨o⟩ := nonempty_finiteEtaleFiber_cover L (Polynomial.X : Polynomial L) (affineLineOrigin L)
  have : LocallyOfFiniteType (affineLineStructureMap L) := locallyOfFiniteType_specPolynomial L
  let j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)) := Nonempty.some IsCofiltered.nonempty
  have : LocallyOfFiniteType (π) := multiplierGroundSpec_finiteType r S
  have : IsClosedImmersion (i) := IsClosedImmersion.spec_of_surjective _ (multiplierZeroMap_surjective r S a)
  have : QuasiCompact (π) := quasiCompact_of_compactSpace _
  have : QuasiCompact g := quasiCompact_of_compactSpace _
  let jp : CompactificationOf (Over.mk (π)) := Nonempty.some IsCofiltered.nonempty
  let jg : CompactificationOf (Over.mk g) := Nonempty.some IsCofiltered.nonempty
  let jz := CompactificationOf.ofProper ((i) ≫ g)
  let T := (pb (Spec.algebraMap L S)).obj (multiplierTopFactor ι ψ L n j₀)
  let AS := affineLineArtinSchreierSheaf L (Rₙ) (χ) B o
  let Z := ↥(multiplierZeroRing r S a)
  let z := multiplierZeroMap r S a b
  let N := (pb (i)).obj (multiplierTopTwist T r G) ⊗ (pb (multiplierConstantMap (F:=L) z)).obj AS
  have freeT : IsLocallyFreeEtaleModule (Rₙ) T := isLocallyFreeEtaleModule_inverseImage _ _
    (isLocallyFreeEtaleModule_homology_two_derivedLowerShriek_tensorUnit L (Rₙ)
      (orderTraceLevel_cardUnit ι ψ L n odd) j₀)
  have freeN : IsLocallyFreeEtaleModule (Rₙ) N := isLocallyFreeEtaleModule_tensor _
    (isLocallyFreeEtaleModule_inverseImage _ _ (topTwist_free freeT r G free))
    (isLocallyFreeEtaleModule_inverseImage _ _ (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf L (Rₙ) (χ) B o))
  obtain ⟨phase⟩ := multiplierPhaseCharacterIso (χ) B o (P) (Stacks.ArtinSchreier.etale_ring L (P))
  obtain ⟨rel⟩ := multiplierSystem_fromClosed ι ψ L n B o j₀ odd nt S r a b G free jp
  let rel' := ((single (0:ℤ)) ⋙ derivedLowerShriek.{0,0} (π) jp (Rₙ)).mapIso (Iso.refl _ ⊗ᵢ phase) ≪≫ rel
  let V := (etaleModuleDirectImage.{0,0} (Rₙ) ((i) ≫ g)).obj N
  let e := (derivedLowerShriekOfProperIso (Rₙ) ((i) ≫ g)).app ((single (0:ℤ)).obj N) ≪≫
    ((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso (etaleModuleDirectImage.{0,0} (Rₙ) ((i) ≫ g)) 0).app N).symm
  have cmp (q : ℤ) : Nonempty (H (q+2*(r:ℤ)) ≅
      (DerivedCategory.Plus.homologyFunctor _ q).obj ((single (0:ℤ)).obj V)) := by
    obtain ⟨c⟩ := BettiPhaseGraph.cohomologyFromFiniteSupport (Rₙ) (π) (i) g jp jg j jz M N (2*(r:ℤ)) q rel'
    exact ⟨c ≪≫ (DerivedCategory.Plus.homologyFunctor _ q).mapIso e⟩
  obtain ⟨c⟩ := cmp 0
  rw [zero_add] at c
  refine ⟨isFiniteTypeLocallyConstant_congr _ (Rₙ)
    (c ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (0:ℤ)).app V).symm
    (isFiniteTypeLocallyConstant_finiteEtalePushforward_modules.{0,0,0} ((i) ≫ g) (Rₙ) N (free_to_lisse freeN)),?_⟩
  intro q ne
  obtain ⟨v⟩ := cmp (q-2*(r:ℤ))
  rw [sub_add_cancel] at v
  apply IsZero.of_iso _ v
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 _ (by omega)
  · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 _ (by omega)

end Compact

def zeroQuotRingEquiv {L : Type} [CommRing L] (S : CommAlgCat.{0} L) (r : ℕ) (a : Fin r → S) :
    (S ⧸ Ideal.span (Set.range a)) ≃+* ↥(multiplierZeroRing r S a) := (multiplierZeroEquiv S r a).toRingEquiv

section Incidence
variable {n m r : ℕ} {T : Type} [CommRing T] (F : Row (m+r) → Poly T n)
local notation "H" => residualRows m r F
local notation "a" => slope m r F

theorem residualEquations_le : equations (H) ≤ equations F := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Ideal.subset_span ⟨Fin.castAdd r j,rfl⟩

variable (L : Type) [Field L] [liftL : Algebra L (Ring (residualRows m r F))]
local notation "S" => (CommAlgCat.of L (Ring (residualRows m r F)))
local notation "i" => multiplierSpec (multiplierZeroMap r (S) (a))

/-- The iterated closed scheme in the multiplier integral is exactly the
simultaneous incidence used for the integral discriminant. -/
def criticalRingEquiv :
    Ring F ≃+* ↥(multiplierZeroRing r (S) (a)) := by
  let J := (equations F).map (Ideal.Quotient.mk (equations (H)))
  let e₁ : Ring F ≃+* (Ring (H) ⧸ J) :=
    (DoubleQuot.quotQuotEquivQuotOfLE (residualEquations_le (m:=m) (r:=r) F)).symm
  let e₂ : (Ring (H) ⧸ J) ≃+* (Ring (H) ⧸ Ideal.span (Set.range (a))) :=
    Ideal.quotEquivOfEq (equations_map_to_residual m r F)
  exact (e₁.trans e₂).trans (zeroQuotRingEquiv (S) r (a))

theorem criticalRingEquiv_mk (x : Poly T n) :
    criticalRingEquiv (m:=m) (r:=r) F L (Ideal.Quotient.mk _ x) =
      multiplierZeroMap r (S) (a) (Ideal.Quotient.mk _ x) := rfl

theorem criticalProjection :
    (i) ≫ projection (H) = (sp ((criticalRingEquiv (m:=m) (r:=r) F L).toRingHom)) ≫ projection F := by
  change (sp ((multiplierZeroMap r (S) (a)).toRingHom)) ≫ projection (H) =
    (sp ((criticalRingEquiv (m:=m) (r:=r) F L).toRingHom)) ≫ projection F
  simp only [projection,Spec.algebraMap,← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun t ↦ (criticalRingEquiv_mk (m:=m) (r:=r) F L (C t)).symm)


private theorem residualProjection_finiteType : LocallyOfFiniteType (projection (H)) := by
  have eq : projection (H) = Spec.algebraMap T (Ring (H)) := by
    unfold projection Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  rw [eq]
  exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

end Incidence

/-- The original Kummer sign coefficient and varying additive characters,
at every precision, on the prescribed positive-dimensional family. -/
def FreePhaseLisseImages {T : Type} [CommRing T] (n m r : ℕ) (F : Row (m+r) → Poly T n) : Prop :=
  let H := residualRows m r F
  ∀ (k : Type) [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (_nt : ψ ≠ 1) (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Ring H)]
    [Nontrivial (Ring H)] (hu : IsUnit (weight H)) (t : ℕ),
    let S := CommAlgCat.of L (Ring H)
    let π := multiplierSpec (multiplierGround S r)
    let R := characterOrderLevel ι ψ t
    let et := (KummerSign.cover_finiteEtale _ hu (freePhaseTwoUnit S odd)).1
    let N := (sheafCompose (base S).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)).obj
      (KummerSign.signSheaf (weight H) et R)
    let P := multiplierLinearPhase r (slope m r F) (value H)
    let M := (etaleModuleInverseImage.{0,0} R π).obj N ⊗ projectMultiplierPhase (orderTraceCharacterLevel ι ψ L t) P
    ∀ j : CompactificationOf (Over.mk (π ≫ projection H)),
      let C := fun q : ℤ ↦ (multiplierCompactDegree R (π ≫ projection H) j q).obj M
      IsFiniteTypeLocallyConstant R (base T).smallEtaleTopology (C (2*(r:ℤ))) ∧
        ∀ q : ℤ, q ≠ 2*(r:ℤ) → IsZero (C q)

theorem lisseImages_of_finiteEtale {T : Type} [CommRing T] (n m r : ℕ) (F : Row (m+r) → Poly T n)
    [IsFinite (projection F)] [Etale (projection F)] : FreePhaseLisseImages n m r F := by
  let H := residualRows m r F
  intro k _ _ ι ψ odd nt L _ _ _ _ _ hu t S π R et N P M j
  let i := multiplierSpec (multiplierZeroMap r S (slope m r F))
  let e := criticalRingEquiv (m:=m) (r:=r) F L
  have : IsIso (sp e.toRingHom) := inferInstanceAs (IsIso (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom)
  have : IsFinite (i ≫ projection H) := by rw [criticalProjection]; infer_instance
  have : Etale (i ≫ projection H) := by rw [criticalProjection]; infer_instance
  have : LocallyOfFiniteType (projection H) := residualProjection_finiteType F
  exact freePhase_finiteEtale_lisse ι ψ L t S r (slope m r F) (value H) odd nt (projection H) j N
    (liftedLine_locallyFree R _ (KummerSign.signSheaf_isLocallyLine _ et hu (freePhaseTwoUnit S odd)))

/-- Arbitrary base change preserves the chart and the coefficient
calculation, with the same sign and phase rows. -/
theorem lisseImages_baseChange {T U : Type} [CommRing T] [CommRing U] (φ : T →+* U)
    (n m r : ℕ) (F : Row (m+r) → Poly T n) [IsFinite (projection F)] [Etale (projection F)] :
    FreePhaseLisseImages n m r (fun i ↦ map φ (F i)) := by
  let G := fun i ↦ map φ (F i)
  let sq := cartesian φ F G (fun _ ↦ rfl)
  have : IsFinite (projection G) := MorphismProperty.of_isPullback sq (inferInstanceAs (IsFinite (projection F)))
  have : Etale (projection G) := MorphismProperty.of_isPullback sq (inferInstanceAs (Etale (projection F)))
  exact lisseImages_of_finiteEtale n m r G

/-- One bounded chart in every residue characteristic when the common
zero incidence is generically étale, including a nonempty critical locus.
The whole positive-dimensional compact direct image is lisse in degree
2r and vanishes in the other degrees at each finite precision. -/
theorem boundedFreePhaseEtaleCut (n m r d b : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (F : Row (m+r) → Poly (Poly K p) n)
      (_cap : ∀ i, (F i).totalDegree ≤ d)
      (_coeff : ∀ (i : Row (m+r)) (e : AffineTerms n d), ((F i).coeff e.val).totalDegree ≤ b)
      (Q : PrimeSpectrum (Poly K p)),
      (∀ x, projection (universalRows n (m+r) d) x = PrimeSpectrum.comap
        ((Ideal.Quotient.mk Q.asIdeal).comp (specialize d F)) ⟨⊥,Ideal.isPrime_bot⟩ →
        EtaleAt (projection (universalRows n (m+r) d)) x) →
      ∃ D : Poly K p, D ∉ Q.asIdeal ∧ D.totalDegree ≤ N ∧
        let G := fun i ↦ map (componentMap Q D) (F i)
        FreePhaseLisseImages n m r G ∧ ∀ (U : Type) [CommRing U] (φ : componentRing Q D →+* U),
          FreePhaseLisseImages n m r (fun i ↦ map φ (G i)) := by
  obtain ⟨N,cut⟩ := boundedEtaleCut n (m+r) d b
  refine ⟨N,fun K _ p F cap coeff Q generic ↦ ?_⟩
  obtain ⟨D,nd,deg,fin,et,_⟩ := cut K p F cap coeff Q generic
  exact ⟨D,nd,deg,lisseImages_of_finiteEtale n m r _,fun _ _ φ ↦ lisseImages_baseChange φ n m r _⟩

end DimensionGrowth.Fourier.ClosedIncidence
