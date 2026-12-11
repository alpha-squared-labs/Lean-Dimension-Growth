/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioClosedAdicRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptUpperDescent
import all DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptUpperDescent

/-! The two-adic compact row on a Jacobson parameter scheme and the character-order row have the
same vanishing criterion, including precision zero of the character-order tower. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality BettiPhaseGraph EllipticArtinSchreier KummerSign EtaleCompactSections EtaleLinearHom
  DimensionGrowth.Fourier ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A] [ConnectedSpace (Spec (.of A))]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (unit : IsUnit u) (two : IsUnit (2:A))
    (et : Algebra.Etale A (Cover u)) (x : GeometricPoint (Spec (.of A)))
    (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) (Y : B.Scheme) [IsNoetherian Y.obj]
    (g : B.obj (Spec (.of A)) hA ⟶ Y) (C : TauCeti.Compactification (B.inclusion.map g))
local notation "V" => Spec (.of A)
local notation "X₀" => B.obj (V) hA
local instance : IsNoetherian (B.obj _ hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "scalar" => algebraMap ℤ_[2] (O)
local notation "D" => orderTraceDiagram ι ψ k r
local notation "line" => (extendCoeff (V) (π)).obj (signSheaf u et (Integral k))
local notation "T" => (D) ⋙ tensorCoefficientRight (line)
local notation "up" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (ModuleCat.uliftFunctor.{1,0} (O))
local notation "res" Z:arg => etaleModuleRestrictScalars (scalar) Z
local notation "J" => stacksCompactification C
attribute [local instance 2000] signedAdicGenericAdjoint signedAdicGenericOverSheafify signedAdicGenericSheafify
local notation "G" => signedOrderAdicSheaf (L:=k) ι ψ r u unit two x B hA
local notation "raw" q:arg => (T) ⋙ chartCompactHigherImage C (O) q
local notation "H" R:arg q:arg => lowerShriekHomology R (B.inclusion.map g) (J) q
local notation "adic" q:arg => LAdicSheaf.padicTower B (X₀) 2 (G) ⋙ H ℤ_[2] q

/-- The actual signed coefficient diagram at all positive precisions is
the integral tower of the signed adic sheaf after scalar restriction. -/
def signedPrecision_adicTowerIso (odd : ringChar k ≠ 2) :
    Deligne.positivePrecision ⋙ (signedPrecisionDiagram ι ψ u et r) ⋙ (res (V)) ≅
      LAdicSheaf.padicTower B (X₀) 2 (G) := by
  let sec := characterOrder_linearSection ι ψ odd
  let sign := splitQuadraticSheafIso (π) sec.choose sec.choose_spec u et
  let L := signSheaf u et (O)
  let twist := (tensorDiagram (D)).mapIso sign
  let model := Functor.isoWhiskerRight twist (up (V)) ≪≫ Functor.isoWhiskerLeft (D)
    (liftedTensorCoefficientRight (O) L)
  exact Functor.isoWhiskerLeft Deligne.positivePrecision (Functor.isoWhiskerRight model (res (V))) ≪≫
    signedOrderDiagram_dyadicTowerIso (L:=k) ι ψ r u unit two et x B hA odd

/-- After restricting coefficients, the whole positive-precision diagram
of actual signed compact rows is the actual levelwise compact direct image
of the adic lattice, with every transition map. -/
def signedCompactRow_adicDiagramIso (q : ℕ) (odd : ringChar k ≠ 2) :
    Deligne.positivePrecision ⋙ (raw q) ⋙ (up Y.obj) ⋙ (res Y.obj) ≅ (adic q) := by
  let c := Functor.isoWhiskerRight (compactHigher_lift C (O) q) (res Y.obj) ≪≫
    Functor.isoWhiskerLeft (up (V)) (lowerShriekHomologyRestrictScalarsIso (scalar) (B.inclusion.map g) (J) q).symm
  exact Functor.isoWhiskerLeft (Deligne.positivePrecision ⋙ (T)) c ≪≫ Functor.isoWhiskerRight
    (signedPrecision_adicTowerIso ι ψ r u unit two et x B hA odd) (H ℤ_[2] q)

/-- A common annihilator for the finite-precision dyadic compact images
kills the original coefficient-order compact row at all precisions. -/
theorem signedRowVanishes_of_adicRow (q : ℕ) (odd : ringChar k ≠ 2)
    (zero : IsZero ((binaryDenominators _).Q.obj (adic q))) : signedRowVanishes C ι ψ r u et q := by
  obtain ⟨b,kill⟩ := (binaryLocalization_isZero_iff _ _).mp zero
  change IsZero ((binaryDenominators _).Q.obj (raw q))
  apply (binaryLocalization_isZero_iff _ _).mpr
  refine ⟨b,NatTrans.ext (funext fun d ↦ ?_)⟩
  obtain ⟨m,rfl⟩ := op_surjective d
  cases m with
  | zero =>
    have z := coefficientAnnihilator_map (tensorCoefficientRight (line) ⋙ chartCompactHigherImage C (O) q)
      (orderTraceDiagram_exponent ι ψ k r 0)
    change (2^0 : ℕ) • 𝟙 ((raw q).obj (op 0)) = 0 at z
    have idZero : 𝟙 ((raw q).obj (op 0)) = 0 := by simpa only [pow_zero,one_nsmul] using z
    change (2^b : ℕ) • 𝟙 ((raw q).obj (op 0)) = 0
    rw [idZero,nsmul_zero]
  | succ m =>
    let E := (up Y.obj) ⋙ (res Y.obj)
    let e := (signedCompactRow_adicDiagramIso ι ψ r u unit two et x B hA Y g C q odd).app (op m)
    have h : (2^b : ℕ) • 𝟙 (E.obj ((raw q).obj (op (m+1)))) = 0 :=
      coefficientAnnihilator_epi e.inv (NatTrans.congr_app kill (op m))
    rw [←E.map_id,←E.map_nsmul,←E.map_zero] at h
    exact E.map_injective h

variable [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]

/-- Vanishing of the unpulled signed character-order row can be checked over a single
algebraically closed field of parameter values. -/
theorem signedRowVanishes_of_adicFieldPoints {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (f : Y.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] (q : ℕ) (odd : ringChar k ≠ 2)
    (van : ∀ s : Spec (.of Ω) ⟶ Y.obj, s ≫ f = Spec.algebraMap K Ω →
      Subsingleton (LAdicSheaf.rationalStalkLeft B Y 2 (LAdicSheaf.higherDirectImageShriek B 2 g (J) (G) q) ⟨Ω,s⟩)) :
    signedRowVanishes C ι ψ r u et q :=
  signedRowVanishes_of_adicRow ι ψ r u unit two et x B hA Y g C q odd
    (@actualCompactRow_zero_of_fieldPoints B (signedAdicGenericAdjoint B) (signedAdicGenericOverSheafify B)
      (signedAdicGenericSheafify B) (X₀) Y _ _ K Ω _ _ _ _ f _ g _ _ _ (J) (G) q van)

end DimensionGrowth.RatioLeray
