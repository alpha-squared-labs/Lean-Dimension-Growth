/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSelectedCompactRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptKummerCompact
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeCompactModelComparison

/-! Pulling a signed affine family back to either parameter curve and
adding its actual phase −κρ preserves vanishing of an entire rational
relative row on the selected integral character. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom BettiPhaseGraph DimensionGrowth.Fourier
  EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients PhasePair
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {k K A D : Type} [Field k] [Fintype k] [Field K] [Algebra k (LaurentPolynomial K)]
    [CommRing A] [Nontrivial A] [Algebra k A] [CommRing D] [Nontrivial D] [Algebra k D]
    (U κ : K) (c : Bool) (α : A →ₐ[k] D) (β : ratioTorusSource U c →ₐ[k] D)
    (f : Spec (.of A) ⟶ Spec (.of (LaurentPolynomial K)))
    [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f] (C : TauCeti.Compactification f)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "W" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) * RatioChart.rho U c
variable (sq : IsPullback (sp α.toRingHom) (sp β.toRingHom) f (Spec.algebraMap (LaurentPolynomial K) (ratioTorusSource U c)))
    (N : TauCeti.Compactification (Spec.map (CommRingCat.ofHom β.toRingHom)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r v : A) (et : Algebra.Etale A (Cover v)) (et' : Algebra.Etale D (Cover (α v)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "χ" n:arg => originalOrderCharacter ι ψ n
local notation "sign" Rg:arg v₀:arg e₀:arg => (extendCoeff (Spec (.of Rg)) (characterOrderMap ι ψ).toRingHom).obj (signSheaf v₀ e₀ (Integral k))
local notation "r₁" => α r + β (W)
local notation "T₀" => orderTraceDiagram ι ψ k r ⋙ tensorCoefficientRight (sign A v et)
local notation "T₁" => orderTraceDiagram ι ψ k (r₁) ⋙ tensorCoefficientRight (sign D (α v) et')
local notation "Q" => (binaryDenominators _).Q

local notation "π" n:arg => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^((n:ℕ)+1))
local notation "up" => sheafCompose (Spec (.of (S))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))

include sq in
/-- At each positive precision the selected row on the complete ratio
curve, including the critical degree, is the pulled-back torus row tensored
with its Artin–Schreier phase. The two relative compactifications can be
chosen independently. -/
def selectedCompactRow_ratioTwistIso (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (n q : ℕ) :
    (up).obj (((T₁) ⋙ chartCompactHigherImage N (O) q).obj (Opposite.op (n+1))) ≅
      (etaleModuleRestrictScalars (π n) (Spec (.of (S)))).obj
        (((etaleModuleInverseImage.{0,0} (Rₙ n) (Spec.algebraMap (R) (S))).obj
          (relativeCompactCohomology (Rₙ n) f (stacksCompactification C)
            (finiteKummerCoefficient v et (Rₙ n) ⊗ affineFourierPhase k (Rₙ n) (χ n) B o r) q)) ⊗
          affineFourierPhase k (Rₙ n) (χ n) B o (W)) := by
  let j := stacksCompactification C
  let j' := j.baseChange sq
  have : QuasiCompact j'.immersion := MorphismProperty.of_isPullback (P:=@QuasiCompact)
    (CompactificationOf.isPullback_baseChangeImmersion sq j) (inferInstanceAs (QuasiCompact C.j))
  let C' := TauCeti.Compactification.ofHom j'.immersion j'.toBase (f:=sp β.toRingHom) j'.obj.hom.w
  let compare := relativeCompactModelsHigher N C' (T₁) (fun a ↦
    ⟨2^a.unop,pow_pos (by decide) _,coefficientAnnihilator_map (tensorCoefficientRight (sign D (α v) et'))
      (orderTraceDiagram_exponent ι ψ k (r₁) a.unop)⟩) properCurveBaseChange q
  let Λ := Rₙ n
  let G := finiteKummerCoefficient v et Λ
  let e := chartKummerPullback α.toRingHom v (α v) rfl et et' Λ
  let H := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} (sp β.toRingHom) j' Λ ⋙
    DerivedCategory.Plus.homologyFunctor _ (q:ℤ)
  let pull := ratioActualRelativeCompactIso U κ c α β f j sq Λ (χ n) B o G r q
  exact (up).mapIso (compare.app (Opposite.op (n+1))) ≪≫
    selectedCompactRow_finitePhaseIso ι ψ (r₁) (α v) et' _ C' B o n q ≪≫
    (etaleModuleRestrictScalars (π n) (Spec (.of (S)))).mapIso
      (H.mapIso (e.symm ⊗ᵢ Iso.refl (affineFourierPhase k Λ (χ n) B o (r₁))) ≪≫ pull)

include sq in
/-- On a Cartesian affine family, all precision maps in the original
relative tower may be retained. The bound on the exponent from the torus
works unchanged after the two base changes and the extra twist. -/
theorem selectedCompactRow_ratioPullback (q : ℕ) (h : IsZero ((Q).obj ((T₀) ⋙ chartCompactHigherImage C (O) q))) :
    IsZero ((Q).obj ((T₁) ⋙ chartCompactHigherImage N (O) q)) := by
  let B := BigEtaleSite.ofSet (∅ : Set Scheme.{0})
  let o := (nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)).some
  let j := stacksCompactification C
  let j' := j.baseChange sq
  have : QuasiCompact j'.immersion := MorphismProperty.of_isPullback (P:=@QuasiCompact)
    (CompactificationOf.isPullback_baseChangeImmersion sq j) (inferInstanceAs (QuasiCompact C.j))
  let C' := TauCeti.Compactification.ofHom j'.immersion j'.toBase (f:=sp β.toRingHom) j'.obj.hom.w
  let compare := relativeCompactModelsHigher C' N (T₁) (fun a ↦
    ⟨2^a.unop,pow_pos (by decide) _,coefficientAnnihilator_map (tensorCoefficientRight (sign D (α v) et'))
      (orderTraceDiagram_exponent ι ψ k (r₁) a.unop)⟩) properCurveBaseChange q
  apply IsZero.of_iso _ ((Q).mapIso compare).symm
  apply (selectedCompactRow_zero_iff_finitePhaseAnnihilator ι ψ (r₁) (α v) et' _ C' B o q).mpr
  obtain ⟨b,hb⟩ := (selectedCompactRow_zero_iff_finitePhaseAnnihilator ι ψ r v et f C B o q).mp h
  refine ⟨b,fun n ↦ ?_⟩
  let Λ := Rₙ n
  let G := finiteKummerCoefficient v et Λ
  have kill := ratioActualRelativeCompact_annihilator U κ c α β f j sq Λ (χ n) B o G r q (2^b) (hb n)
  let e := chartKummerPullback α.toRingHom v (α v) rfl et et' Λ
  let H := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} (sp β.toRingHom) j' Λ ⋙
    DerivedCategory.Plus.homologyFunctor _ (q:ℤ)
  let t := H.mapIso (e ⊗ᵢ Iso.refl (affineFourierPhase k Λ (χ n) B o (r₁)))
  let A₀ := H.obj ((etaleModuleInverseImage.{0,0} Λ (sp α.toRingHom)).obj G ⊗ affineFourierPhase k Λ (χ n) B o (r₁))
  let A₁ := H.obj (finiteKummerCoefficient (α v) et' Λ ⊗ affineFourierPhase k Λ (χ n) B o (r₁))
  change (2^b : ℕ) • 𝟙 A₀ = 0 at kill
  change (2^b : ℕ) • 𝟙 A₁ = 0
  have through {F G : EtaleModules.{0,0} Λ (Spec (.of (S)))} (e : F ≅ G) (z : (2^b : ℕ) • 𝟙 F = 0) :
      (2^b : ℕ) • 𝟙 G = 0 := by
    apply (cancel_epi e.hom).mp
    simpa only [Preadditive.comp_nsmul,Preadditive.nsmul_comp,Category.id_comp,Category.comp_id,
      zero_comp,comp_zero] using congrArg (fun a : F ⟶ F ↦ a ≫ e.hom) z
  exact through (F:=A₀) (G:=A₁) t kill

end DimensionGrowth.RatioLeray
