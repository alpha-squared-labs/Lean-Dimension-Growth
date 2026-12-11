/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptRankCutoff
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierNativeCellCoefficient
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityDerivedCompactImageLift

/-! Compare the relative rows used in the public-rank criterion with the
finite-character relative direct image on exactly the same compactification. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality BettiPhaseGraph EtaleCompactSections EtaleLinearHom EtaleSiteComparison
  DimensionGrowth.Fourier PhasePair EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

local notation "up" R:arg S:arg => sheafCompose (Scheme.smallEtaleTopology S) (ModuleCat.uliftFunctor.{1,0} R)

/-- The compact higher image with small coefficients, raised to the Stacks
universe, is canonically the compact cohomology sheaf of the raised input.
The comparison is natural before choosing a coefficient sheaf. -/
def compactHigher_lift {X Y : Scheme.{0}} {f : X ⟶ Y} (C : TauCeti.Compactification f)
    (R : Type) [CommRing R] (q : ℕ) :
    chartCompactHigherImage C R q ⋙ (up R Y) ≅ (up R X) ⋙ lowerShriekHomology R f (stacksCompactification C) q := by
  let E := etaleModuleExtensionByZero.{0,0} R C.j
  let P := Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R C.p
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} R Y) (q:ℤ)
  have : E.Additive := etaleModuleExtensionByZero_additive.{0,0} R C.j
  have : E.PreservesHomology := stacksModuleExtensionPreservesHomology C.j R
  have : PreservesFiniteLimits E := Functor.preservesFiniteLimits_of_preservesHomology E
  have : PreservesFiniteColimits E := Functor.preservesFiniteColimits_of_preservesHomology E
  let a := Functor.isoWhiskerLeft (extensionByZero C.j R) (moduleHigherCoefficientLift R C.p q)
  let b := Functor.isoWhiskerRight (coefficientLiftStacksModuleExtensionByZero C.j R).symm (P.rightDerived q)
  let c := Functor.isoWhiskerLeft ((up R X) ⋙ E) (Stacks.DerivedIndexing.rightDerivedIso P q)
  let t := Functor.isoWhiskerRight (exactDerivedSingle E).symm (P.rightDerivedFunctorPlus ⋙ H)
  exact a ≪≫ b ≪≫ c ≪≫ Functor.isoWhiskerLeft (up R X) t ≪≫
    Functor.isoWhiskerLeft (up R X) (lowerShriekHomologyIsoSingle R f (stacksCompactification C) q).symm

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r v : A) (et : Algebra.Etale A (Cover v))
    {Y : Scheme.{0}} (f : Spec (.of A) ⟶ Y) (C : TauCeti.Compactification f)
local notation "O" => ↥(characterOrder ι ψ)
local notation "sign" => (extendCoeff (Spec (.of A)) (characterOrderMap ι ψ).toRingHom).obj (signSheaf v et (Integral k))
local notation "T" => orderTraceDiagram ι ψ k r ⋙ tensorCoefficientRight (sign)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "π" n:arg => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^((n:ℕ)+1))
local notation "χ" n:arg => originalOrderCharacter ι ψ n
local notation "J" => stacksCompactification C

/-- The actual row of the selected-character tower at every positive
precision, with its original Kummer sign and Artin–Schreier phase, on the
relative target scheme before taking any stalk or global sections. -/
def selectedCompactRow_finitePhaseIso (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (n q : ℕ) :
    (up (O) Y).obj (((T) ⋙ chartCompactHigherImage C (O) q).obj (op (n+1))) ≅
      (etaleModuleRestrictScalars (π n) Y).obj (relativeCompactCohomology (Rₙ n) f (J)
        ((finiteKummerCoefficient v et (Rₙ n)) ⊗ affineFourierPhase k (Rₙ n) (χ n) B o r) q) := by
  let h := (orderLevelMap ι ψ (n+1)).comp (modPow k (n+1))
  let X := Spec (.of A)
  let F := finiteEtaleSignedCoefficient h v et r (χ n)
  let V := etaleModuleRestrictScalars (π n) Y
  let H := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} f (J) (Rₙ n) ⋙
    DerivedCategory.Plus.homologyFunctor _ (q:ℤ)
  let e := finiteSigned_cellCoefficientIso h (RingHom.id A) v et et r (χ n) B o
  have s : Spec.map (CommRingCat.ofHom (RingHom.id A)) = 𝟙 X := Spec.map_id _
  let change : F ≅ (finiteKummerCoefficient v et (Rₙ n)) ⊗ affineFourierPhase k (Rₙ n) (χ n) B o r :=
    e ≪≫ ((eqToIso (by rw [s]) ≪≫ (etaleModuleInverseImageIdIso.{0,0} (Rₙ n) X).app (finiteKummerCoefficient v et (Rₙ n))) ⊗ᵢ Iso.refl _)
  exact (compactHigher_lift C (O) q).app ((T).obj (op (n+1))) ≪≫
    (lowerShriekHomology (O) f (J) q).mapIso (signedPrecisionDiagram_levelIso ι ψ v et r n) ≪≫
    (lowerShriekHomologyRestrictScalarsIso (π n) f (J) q).app F ≪≫
    V.mapIso ((lowerShriekHomologyIsoSingle (Rₙ n) f (J) q).app F ≪≫ H.mapIso change)

private theorem faithfulAnnihilator {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Faithful] (a : C) (m : ℕ) :
    m • 𝟙 (F.obj a) = 0 ↔ m • 𝟙 a = 0 := by
  rw [←F.map_id,←F.map_nsmul,←F.map_zero a a]
  exact F.map_injective.eq_iff

private theorem isoAnnihilator {C : Type*} [Category* C] [Preadditive C] {a b : C} (e : a ≅ b) (m : ℕ) :
    m • 𝟙 a = 0 ↔ m • 𝟙 b = 0 := by
  have push {x y : C} (i : x ≅ y) (h : m • 𝟙 x = 0) : m • 𝟙 y = 0 := by
    apply (cancel_epi i.hom).mp
    simpa only [Preadditive.comp_nsmul,Preadditive.nsmul_comp,Category.id_comp,Category.comp_id,zero_comp,comp_zero]
      using congrArg (fun g : x ⟶ x ↦ g ≫ i.hom) h
  exact ⟨push e,push e.symm⟩

/-- Rational vanishing of a full relative row is equivalent to one
annihilator for the finite-coefficient Artin–Schreier and Kummer compact
images in all positive precisions. No compatibility of auxiliary bases in
these finite-coefficient comparisons is required. -/
theorem selectedCompactRow_zero_iff_finitePhaseAnnihilator (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X)) (q : ℕ) :
    IsZero ((binaryDenominators _).Q.obj ((T) ⋙ chartCompactHigherImage C (O) q)) ↔
      ∃ b : ℕ, ∀ n : ℕ, (2^b : ℕ) • 𝟙 (relativeCompactCohomology (Rₙ n) f (J)
        ((finiteKummerCoefficient v et (Rₙ n)) ⊗ affineFourierPhase k (Rₙ n) (χ n) B o r) q) = 0 := by
  let W := (T) ⋙ chartCompactHigherImage C (O) q
  have compare (n m : ℕ) : m • 𝟙 (W.obj (op (n+1))) = 0 ↔
      m • 𝟙 (relativeCompactCohomology (Rₙ n) f (J)
        ((finiteKummerCoefficient v et (Rₙ n)) ⊗ affineFourierPhase k (Rₙ n) (χ n) B o r) q) = 0 :=
    (faithfulAnnihilator (up (O) Y) _ m).symm.trans
      ((isoAnnihilator (selectedCompactRow_finitePhaseIso ι ψ r v et f C B o n q) m).trans
        (faithfulAnnihilator (etaleModuleRestrictScalars (π n) Y) _ m))
  rw [binaryLocalization_isZero_iff]
  apply exists_congr
  intro b
  constructor
  · intro eq n
    apply (compare n _).mp
    exact congrArg (fun h : W ⟶ W ↦ h.app (op (n+1))) eq
  · intro eq
    apply NatTrans.ext
    funext i
    obtain ⟨n,rfl⟩ := Opposite.op_surjective i
    cases n with
    | zero =>
      have z := coefficientAnnihilator_map (tensorCoefficientRight (sign) ⋙ chartCompactHigherImage C (O) q)
        (orderTraceDiagram_exponent ι ψ k r 0)
      change (2^0 : ℕ) • 𝟙 (W.obj (op 0)) = 0 at z
      have idZero : 𝟙 (W.obj (op 0)) = 0 := by simpa only [pow_zero,one_nsmul] using z
      change (2^b : ℕ) • 𝟙 (W.obj (op 0)) = 0
      rw [idZero,nsmul_zero]
    | succ n => exact (compare n _).mpr (eq n)

end DimensionGrowth.RatioLeray
