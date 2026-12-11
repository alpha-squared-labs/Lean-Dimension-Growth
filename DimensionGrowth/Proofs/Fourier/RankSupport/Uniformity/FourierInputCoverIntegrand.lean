/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverOpen
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftIntegrand

/-! Pullback of the original xy integrand on the shifted chart after changing
the input ring, with the downstairs input complex pulled back to the covering input. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A B : Type} [Field k] [Fintype k] [CommRing A] [CommRing B]
  [Algebra A B] [Algebra k A] [Algebra k B] [IsScalarTower k A B] (ξ : A)
local notation "Freq" R:arg => Localization.Away (Polynomial.X+1 : Polynomial R)
local notation "W" R:arg c:arg => Localization.Away (algebraMap R (Freq R) c)
local notation "U" c:arg => Localization.Away c
local notation "b" => algebraMap A B
local notation "ξ₁" => (b) ξ
local notation "phase" R:arg c:arg => frequencyShiftInputMap c (IsLocalization.Away.invSelf (S := (U c)) c) *
  algebraMap (Freq R) (W R c) (algebraMap (Polynomial R) (Freq R) Polynomial.X)
local notation "i₀" => Spec.map (CommRingCat.ofHom (frequencyShiftInputMap ξ))
local notation "i₁" => Spec.map (CommRingCat.ofHom (frequencyShiftInputMap (ξ₁)))
local notation "u" => Spec.map (CommRingCat.ofHom (IsLocalization.Away.map (U ξ) (U (ξ₁)) (b) ξ))
local notation "g" => Spec.map (CommRingCat.ofHom (frequencyShift_chartOpenMap B ξ))
variable [ConnectedSpace (Spec (CommRingCat.of (Localization.Away (algebraMap A
    (Localization.Away (Polynomial.X+1 : Polynomial A)) ξ))))]
  [ConnectedSpace (Spec (CommRingCat.of (Localization.Away (algebraMap B
    (Localization.Away (Polynomial.X+1 : Polynomial B)) (algebraMap A B ξ)))))]
  (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (site : BigEtaleSite.{0})
  (sa : schemeSizeBelow site.cutoff (Spec (.of (W A ξ)))) (sb : schemeSizeBelow site.cutoff (Spec (.of (W B (algebraMap A B ξ)))))
  (za : GeometricPoint (Spec (.of (W A ξ)))) (zb : GeometricPoint (Spec (.of (W B (algebraMap A B ξ)))))
local notation "L₀" o:arg => artinSchreierLevelSheaf k (W A ξ) (phase A ξ) Λ ψ site sa za o
local notation "L₁" o:arg => artinSchreierLevelSheaf k (W B (ξ₁)) (phase B (ξ₁)) Λ ψ site sb zb o
local notation "pb" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "int" R:arg c:arg N:arg => (etaleDerivedTensor.{0,0} Λ (Spec (.of (W R c)))).obj
  ((DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of (W R c)))) 0).obj N)

/-- The actual pulled-back integrand on the covering chart is the original
phase applied to the pulled-back input complex. -/
def frequencyShift_coverIntegrand
    (a : (finiteEtaleFiberFunctor za).obj (cover k (W A ξ) (phase A ξ)))
    (b₀ : (finiteEtaleFiberFunctor zb).obj (cover k (W B (ξ₁)) (phase B (ξ₁))))
    (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of (Localization.Away ξ))))) :
    (pb (g)).obj ((int A ξ (L₀ a)).obj ((pb (i₀)).obj K)) ≅
      (int B (ξ₁) (L₁ b₀)).obj ((pb (i₁)).obj ((pb (u)).obj K)) := by
  let φ := frequencyShift_chartOpenAlg (B := B) ξ k
  let e := (frequencyPhasePullback Λ ψ site sa sb za zb φ (phase A ξ) (phase B (ξ₁))
    (frequencyShift_chartOpenPhase (B := B) ξ) a b₀).some
  exact frequencyPhasePullbackTensor Λ (g) (i₀) ((i₁) ≫ (u))
    (frequencyShift_chartOpenProjection (B := B) ξ) e K ≪≫ (int B (ξ₁) (L₁ b₀)).mapIso
      ((etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ (i₁) (u)).app K)

end DimensionGrowth.Fourier
