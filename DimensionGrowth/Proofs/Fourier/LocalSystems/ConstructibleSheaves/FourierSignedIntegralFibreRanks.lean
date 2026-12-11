/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralCompactFibreDiagram
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactOrderRankLimit
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingSigned

/-! The rational integral-order rank of the actual signed coefficient on
the geometric fibre is constant on every connected lisse stratum. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EtaleCompactSections BettiPhaseGraph EtaleLinearHom EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
  (B : BigEtaleSite.{0}) (Y : B.Scheme) (π : Spec (.of A) ⟶ Y.obj) (j : CompactificationOf (Over.mk π))
  (Z : B.Scheme) (g : Z.obj ⟶ Y.obj)
local notation "O" => ↥(characterOrder ι ψ)
local notation "X₀" => Spec (.of A)
local notation "T" => signedPrecisionDiagram ι ψ u et r
local notation "R" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "H" n:arg i:arg => signedOrderCompactCohomology u et r B Y π j ι ψ n i
local notation "D" i:arg => signedStratumCohomologyDiagram ι ψ u et r B Y π j Z g i
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)
local notation "pt" x:arg => (GeometricPoint.map x g).hom
local notation "fst₀" x:arg => pullback.fst π (pt x)
local notation "snd₀" x:arg => pullback.snd π (pt x)
local notation "sq₀" x:arg => IsPullback.of_hasPullback π (pt x)
local notation "pb" h:arg => etaleModuleInverseImage.{0,0} (O) h
local notation "st" x:arg => etaleModuleStalkFunctor.{0,1,0} B Z (O) x

theorem signedPrecisionDiagram_torsion (d : ℕᵒᵖ) :
    isTorsionPlus.{0,0} (O) (X₀) ((DerivedCategory.Plus.singleFunctor _ 0).obj ((T).obj d)) := by
  let U := sheafCompose (X₀).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
  have : U.Additive := ⟨by intros;rfl⟩
  let F := (extendCoeff (X₀) (characterOrderMap ι ψ).toRingHom).obj (signSheaf u et (Integral k))
  let C := tensorCoefficientRight F ⋙ U
  have kill := coefficientAnnihilator_map C (orderTraceDiagram_exponent ι ψ k r d.unop)
  have tors := isTorsionEtaleModule_of_nsmul_id_eq_zero_typeZero ((T).obj d) (2^d.unop) (pow_pos (by decide) _) kill
  intro q
  by_cases zero : q=0
  · subst q
    exact IsTorsionEtaleModule.of_iso (O) (X₀)
      ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C:=EtaleModules.{0,0} (O) (X₀)) 0).app _).symm tors
  · apply isTorsionEtaleModule_of_isZero
    change IsZero ((DerivedCategory.homologyFunctor _ q).obj ((DerivedCategory.singleFunctor _ 0).obj _))
    rcases lt_or_gt_of_ne zero with h|h
    · exact DerivedCategory.isZero_of_isGE _ 0 q h
    · exact DerivedCategory.isZero_of_isLE _ 0 q h

/-- The rank of the original full tower on the true geometric fibre is the
rank of the inverse limit of the stratum cohomology stalks. All transitions
are kept, including the passage between the positive and whole towers. -/
theorem signedStratum_fibreOrderRank (i : ℤ) (x : GeometricPoint Z.obj) :
    multiplierCompactOrderRank ι ψ (snd₀ x) (j.baseChange (sq₀ x)) i ((T) ⋙ (pb (fst₀ x))) =
      Module.finrank (Kχ) ((rat).obj (limit ((D i) ⋙ (st x)))) := by
  let U := Deligne.positivePrecision ⋙ (T)
  let F := ((T) ⋙ (pb (fst₀ x))) ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
    compactlySupportedCohomologyGroup.{0,0} x.residueField (snd₀ x) (j.baseChange (sq₀ x)) (O) i
  let iso := integralCompactDiagram_stratumFibre (O) j U (fun d ↦
    signedPrecisionDiagram_torsion ι ψ u et r (Deligne.positivePrecision.obj d)) B Z g x i
  let eq : limit ((D i) ⋙ (st x)) ≅ limit F :=
    HasLimit.isoOfNatIso iso ≪≫ Functor.Initial.limitIso Deligne.positivePrecision F
  exact multiplierCompactOrderRank_of_limitIso ι ψ (snd₀ x) (j.baseChange (sq₀ x)) i ((T) ⋙ (pb (fst₀ x))) eq

/-- Connected lisse strata have constant characteristic-zero compact
ranks on the original signed geometric fibres. -/
theorem signedStratum_fibreOrderRank_eq [ConnectedSpace Z.obj] (i : ℤ)
    (loc : ∀ n,IsFiniteTypeLocallyConstant (R n) Z.obj.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) g).obj (H n i))) (x y : GeometricPoint Z.obj) :
    multiplierCompactOrderRank ι ψ (snd₀ x) (j.baseChange (sq₀ x)) i ((T) ⋙ (pb (fst₀ x))) =
    multiplierCompactOrderRank ι ψ (snd₀ y) (j.baseChange (sq₀ y)) i ((T) ⋙ (pb (fst₀ y))) := by
  rw [signedStratum_fibreOrderRank ι ψ u et r B Y π j Z g i x,signedStratum_fibreOrderRank ι ψ u et r B Y π j Z g i y]
  exact signedStratumCohomologyDiagram_rank ι ψ u et r B Y π j Z g i loc x y (orderToCharacterField ι ψ)
end DimensionGrowth.Fourier
