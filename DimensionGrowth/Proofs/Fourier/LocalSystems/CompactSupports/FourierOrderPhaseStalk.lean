/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderFirstPrecision
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceComparison
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFibreTwistPhase
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPhasePullback
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram

/-! Finite Fourier stalks detecting the actual specialized compact rank on
an affine source chart with its polynomial phase and constant input. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CategoryTheory.Limits
  Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EtaleCompactSections EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k Ω S : Type} [Field k] [Fintype k] [Field Ω] [CommRing S] [Nontrivial S]
    [Algebra k S] [Algebra Ω S] (Λ : Type) [CommRing Λ] [Finite Λ] (χ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "Xₛ" => Spec (CommRingCat.of S)
local notation "f" => Spec.algebraMap Ω S
local notation "S₀" => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ (Xₛ)) (0:ℤ)
local notation "U" => (𝟙_ (EtaleModules.{0,0} Λ (Xₛ)))
local notation "G" s:arg => ArtinSchreierTwist.characterSheaf s (ArtinSchreierTwist.finiteEtale_fibre k S s).1 χ

/-- Absolute compact cohomology of the Fourier phase applied to the constant
input agrees with the lifted small-site module used at this finite precision. -/
def compactPhase_unitComparison (s : S) (C : TauCeti.Compactification (f)) (d : ℕ) :
    (compactlySupportedCohomologyGroup.{0,0} Ω (f) (EndpointOrthogonality.stacksCompactification C) Λ d).obj
      ((affineFourierTwist k Λ χ B o s).obj ((S₀).obj (U))) ≅
    (ModuleCat.uliftFunctor.{1,0} Λ).obj ((fourierCompactModuleFunctor C.j Λ d).obj (G s)) := by
  let L := affineFourierPhase k Λ χ B o s
  let Q := compactlySupportedCohomologyGroup.{0,0} Ω (f) (EndpointOrthogonality.stacksCompactification C) Λ d
  let h := affineFourierPhase_exact k Λ χ B o s
  have := h.1
  have := h.2.1
  have := h.2.2
  let e := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (tensorRight L) 0).app (U)
  let a := (multiplierPhaseCharacterIso χ B o s (ArtinSchreierTwist.finiteEtale_fibre k S s).1).some
  exact Q.mapIso (e ≪≫ (S₀).mapIso ((λ_ L) ≪≫ a.symm)) ≪≫
    ((EndpointOrthogonality.compactModuleComparison Λ Ω (f) (EndpointOrthogonality.stacksCompactification C) d).app (G s)).symm

/-- Over the original field the trace character of the quotient diagram is
the character used by the finite Fourier comparison at every positive precision. -/
theorem orderTrace_originalCharacter (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r : ℕ) :
    orderTraceCharacterLevel ι ψ k (r+1) = originalOrderCharacter ι ψ r := by
  apply DFunLike.ext
  intro a
  have h := (orderTraceCharacterLevel_value ι ψ k (r+1) a).symm
  change _ = (orderLevelMap ι ψ (r+1)) (ArtinSchreierTwist.FiniteCoefficients.universal k (ZMod (2^(r+1))) (Algebra.trace k k a)) at h
  rw [Algebra.trace_self_apply] at h
  exact h

end DimensionGrowth.Fourier
namespace DimensionGrowth.Twists
open DimensionGrowth.Fourier BettiPhaseGraph EtaleCompactSections EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n m : ℕ} (T : Twists k p n m)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {S : Type} [CommRing S] [Nontrivial S] [Algebra (Alg k) S] [Algebra k S]
    [IsScalarTower k (Alg k) S] [Algebra.FiniteType (Alg k) S] (z : Vec (Alg k) p) (x : Fin n → S)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "Ω" => Alg k
local notation "Λ" => characterOrderLevel ι ψ 1
local notation "χ" => orderTraceCharacterLevel ι ψ k 1
local notation "V" => MvPolynomial (Fin m) (Alg k)
local notation "sp" a:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom a))
local notation "out" => sp ((MvPolynomial.aeval (T.chartOutput z x) : (V) →ₐ[Ω] S).restrictScalars k)
local notation "ev" => (MvPolynomial.aeval x : Poly (Alg k) n →ₐ[Alg k] S)
local notation "U" => (DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj (𝟙_ (EtaleModules.{0,0} (Λ) (Spec (.of S))))

/-- The actual precision-one degree d-m-e stalk of the constant-input
Fourier transform of the frozen chart output. -/
@[expose] def chartOutput_firstStalk
    (jh : CompactificationOf (Over.mk (out))) (j : CompactificationOf (Over.mk (blockProjection (Ω) m)))
    (w : Vec (Alg k) m) (d : ℕ) (e : ℤ) : ModuleCat.{1} (Λ) :=
    let input := (derivedLowerShriek.{0,0} (out) jh (Λ)).obj
      ((affineFourierTwist k (Λ) (originalOrderCharacter ι ψ 0) B o ((ev) (T.phasePolynomial z 0))).obj (U))
    let atW := etaleModuleInverseImage.{0,0} (Λ) (sp (MvPolynomial.aeval w : (V) →ₐ[Ω] Ω))
    let F := relativeVectorTransform k (Ω) m (Λ) (originalOrderCharacter ι ψ 0) B o j
    (etaleModuleGlobalSections.{0,0} (Λ) (Spec (.of (Ω)))).obj
      (atW.obj ((DerivedCategory.Plus.homologyFunctor _ ((d:ℤ)-m-e)).obj (F.obj (input⟦e⟧))))

/-- A nonzero original compact rank of the frozen affine polynomial phase is
detected in degree d-m-e of the normalized Fourier stalk at precision one. -/
theorem chartOutput_rank_firstStalk (odd : ringChar k ≠ 2)
    (jh : CompactificationOf (Over.mk (out))) (j : CompactificationOf (Over.mk (blockProjection (Ω) m)))
    (C : TauCeti.Compactification (Spec.algebraMap (Ω) S)) (w : Vec (Alg k) m) (d : ℕ) (e : ℤ)
    (live : compactTowerRank C.j (fourierIntegralLevelDiagram (k := k) ((ev) (T.phasePolynomial z w))) ι ψ d ≠ 0) :
    ¬ IsZero (T.chartOutput_firstStalk ι ψ z x B o jh j w d e) := by
  unfold chartOutput_firstStalk
  rw [← orderTrace_originalCharacter ι ψ 0]
  dsimp only
  intro zero
  let a := T.chartOutput_fourierStalk z x (Λ) (χ) B o jh j (EndpointOrthogonality.stacksCompactification C) (U) w d e
  let b := compactPhase_unitComparison (Λ) (χ) B o ((ev) (T.phasePolynomial z w)) C d
  have z₁ := zero.of_iso (a ≪≫ b).symm
  exact compactPhaseRank_firstPrecision ι ψ _ C.j d odd live
    (ModuleCat.isZero_iff_subsingleton.mpr ((ULift.moduleEquiv (R := (Λ)) (M := (fourierCompactModuleFunctor C.j (Λ) d).obj
      (ArtinSchreierTwist.characterSheaf ((ev) (T.phasePolynomial z w)) (ArtinSchreierTwist.finiteEtale_fibre k S _).1 (χ)))).toEquiv.subsingleton_congr.mp
      (ModuleCat.isZero_iff_subsingleton.mp z₁)))

/-- On the full affine source with trivial Kummer coefficient, the test
applies to the shared geometric rank itself. -/
theorem affineSpace_rank_firstStalk (base : EtaleData) (odd : ringChar k ≠ 2)
    (z : Vec (Alg k) p)
    (jh : CompactificationOf (Over.mk (sp ((MvPolynomial.aeval (T.chartOutput z (MvPolynomial.X : Fin n → Poly (Alg k) n)) :
      (V) →ₐ[Ω] Poly (Alg k) n).restrictScalars k))))
    (j : CompactificationOf (Over.mk (blockProjection (Ω) m)))
    (C : TauCeti.Compactification (Spec.algebraMap (Ω) (Poly (Alg k) n)))
    (w : Vec (Alg k) m) (d : ℕ) (e : ℤ)
    (live : (base.withGeometricRanks ι).rank (geometricPolynomialPhase Set.univ (T.phasePolynomial z w)) ψ 0 d ≠ 0) :
    ¬ IsZero (T.chartOutput_firstStalk ι ψ z MvPolynomial.X B o jh j w d e) := by
  apply T.chartOutput_rank_firstStalk ι ψ z MvPolynomial.X B o odd jh j C w d e
  rw [MvPolynomial.aeval_X_left_apply]
  exact fun h ↦ live ((geometricRanks_onAffineSpace base odd _ C d ι ψ).trans h)

end DimensionGrowth.Twists
