/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionDualRestriction
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionCompactPairing
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionCompactDegreeZero
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientSectionAmplitude
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkSectionBounds

/-! The actual compact ranks outside the cohomological range and the
affine vanishing on the ordinary side are built in. The geometric input
consists of finite-level compact pairings, ordinary restriction maps
and the finite-field trace formula on their affine sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel multiplierRing_nontrivial
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)]
local notation "O" => ↥(characterOrder ι ψ)
local notation "Ω" => Alg k
local notation "embed" => ι.comp (characterCoefficientField ι ψ).val.toRingHom
variable {X : Scheme.{0}}

def SectionPairingGeometry (f : X ⟶ Spec (.of Ω)) (j : CompactificationOf (Over.mk f))
    (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) X) (N D : ℕ) (signed : Bool) : Prop :=
  SectionLowerPairing ι ψ f j T N ∧ Nonempty (SectionRestrictionGeometry ψ L (embed) N D signed ι
    (fun q ↦ multiplierCompactOrderRank ι ψ f j q T))

theorem SectionPairingGeometry.traceFlag [IsAffine X] (f : X ⟶ Spec (.of Ω)) [LocallyOfFiniteType f]
    (j : CompactificationOf (Over.mk f)) (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) X)
    {N D : ℕ} {signed : Bool} (pos : 0 < N) (odd : ringChar k≠2)
    (dim : topologicalKrullDim X≤N)
    (out : ∀ q : ℤ,q≤0 ∨ 2*(N:ℤ)<q → multiplierCompactOrderRank ι ψ f j q T=0)
    (data : SectionPairingGeometry ι ψ L f j T N D signed) :
    Nonempty (SectionTraceFlag ψ L (embed) N D signed (fun q ↦ multiplierCompactOrderRank ι ψ f j q T)) := by
  obtain ⟨pairing,⟨F⟩⟩ := data
  refine ⟨F.toTraceFlag pos ?_⟩
  intro q bounds
  by_cases outside : q≤0 ∨ 2*(N:ℤ)<q
  · exact out q outside
  have le : q.toNat<N := by omega
  have eq : (q.toNat:ℤ)=q := by omega
  rw [←eq]
  have : NeZero (2:Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  exact multiplierCompactOrderRank_below_of_pairing ι ψ f j T dim (by omega) le pairing

variable {m n : ℕ} (h : Poly (Alg k) m)
local notation "chart" => multiplierChartAlgebra (L:=L) h
local notation "Aₙ" => ↥(multiplierRing (chart) n)
local notation "l" => algebraMap (Poly Ω m) (Localization.Away h)
local notation "up" A:arg => sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) h)
local notation "value" p:arg => multiplierAmbientEvaluation (chart) (l) (MvPolynomial.map (algebraMap L Ω) p)
local notation "phase" p:arg => orderTraceDiagram ι ψ L (value p) ⋙ up (Aₙ)

def AdditiveSectionPairings (D : ℕ) : Prop :=
  ∀ [Nontrivial (chart)] (p : MvPolynomial (Fin n ⊕ Fin m) L),p.totalDegree≤D →
    ∃ j : CompactificationOf (Over.mk ((pr) ≫ (g))),
      SectionPairingGeometry ι ψ L ((pr) ≫ (g)) j (phase p) (m+n) D false

def SignedSectionPairings (D : ℕ) : Prop :=
  ∀ [Nontrivial (chart)] (p : MvPolynomial (Fin n ⊕ Fin m) L),p.totalDegree≤D →
    ∃ j : CompactificationOf (Over.mk ((pr) ≫ (g))), ∀ et : Algebra.Etale (chart) (KummerSign.Cover ((l) h)),
      let N := (up (chart)).obj (KummerSign.signSheaf ((l) h) et (O))
      SectionPairingGeometry ι ψ L ((pr) ≫ (g)) j
        ((phase p) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (pr)).obj N)) (m+n) D true

theorem additiveSectionFlags_of_pairings {D : ℕ} (pos : 0 < m) (odd : ringChar k≠2)
    (data : AdditiveSectionPairings ι ψ L (n:=n) h D) : AdditiveSectionFlags ι ψ L (n:=n) h D := by
  intro _ p deg
  obtain ⟨j,F⟩ := data p deg
  have : LocallyOfFiniteType (pr) := multiplierGroundSpec_finiteType n (chart)
  have : LocallyOfFiniteType (g) := multiplierChartGround_finiteType (L:=L) h
  refine ⟨j,F.traceFlag ι ψ L _ _ _ (by omega) odd (multiplierChart_ambientDimension (L:=L) h n) ?_⟩
  intro q bounds
  by_cases zero : q=0
  · subst q
    exact (ambientSectionRank_degreeZero ι ψ L h pos odd (value p) j).1
  exact (ambientSectionRank_outside ι ψ L h odd (value p) j q (by omega)).1

theorem signedSectionFlags_of_pairings {D : ℕ} (pos : 0 < m) (odd : ringChar k≠2)
    (data : SignedSectionPairings ι ψ L (n:=n) h D) : SignedSectionFlags ι ψ L (n:=n) h D := by
  intro _ p deg
  obtain ⟨j,F⟩ := data p deg
  have : LocallyOfFiniteType (pr) := multiplierGroundSpec_finiteType n (chart)
  have : LocallyOfFiniteType (g) := multiplierChartGround_finiteType (L:=L) h
  refine ⟨j,fun et ↦ (F et).traceFlag ι ψ L _ _ _ (by omega) odd (multiplierChart_ambientDimension (L:=L) h n) ?_⟩
  intro q bounds
  by_cases zero : q=0
  · subst q
    exact (ambientSectionRank_degreeZero ι ψ L h pos odd (value p) j).2 et
  exact (ambientSectionRank_outside ι ψ L h odd (value p) j q (by omega)).2 _

end DimensionGrowth.BettiPhaseGraph
namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

def AmbientSectionPairingInput (ι : Coeff →+* ℂ) : Prop :=
  ∀ (m n e : ℕ), 0 < m → ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ),
      (e+1)*2 < ringChar k → ringChar k≠2 → ψ≠1 →
      ∀ (L : IntermediateField k (Alg k)) [FiniteDimensional k L] [Fintype L],
        AdditiveSectionPairings ι ψ L (m:=m) (n:=n) 1 (e+1) ∧
          ∀ j : Fin m,SignedSectionPairings ι ψ L (n:=n) (MvPolynomial.X j) (e+1)

theorem uniformBetti_of_sectionPairings (seed : EtaleData) (ι : Coeff →+* ℂ)
    (geometry : AmbientSectionPairingInput ι) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  apply uniformBetti_of_geometricSectionFlags
  intro m n e pos k _ _ ψ large odd nt L _ _
  obtain ⟨add,sign⟩ := geometry m n e pos k ψ large odd nt L
  exact ⟨additiveSectionFlags_of_pairings ι ψ L _ pos odd add,
    fun j ↦ signedSectionFlags_of_pairings ι ψ L _ pos odd (sign j)⟩

end DimensionGrowth
