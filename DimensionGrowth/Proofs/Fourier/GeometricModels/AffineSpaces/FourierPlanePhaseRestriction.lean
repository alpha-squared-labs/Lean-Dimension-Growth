/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyOpenStalk
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftIntegrand

/-! The phase and both coordinates on a principal frequency open of the
full reciprocal input–frequency plane. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] (ξ : A) (d : Polynomial A)
local notation "R" => Polynomial A
local notation "Freq" => Localization.Away d
local notation "U" => Localization.Away ξ
local notation "r" => algebraMap A (R) ξ
local notation "W" => Localization.Away (r)
local notation "V" => Localization.Away (algebraMap A (Freq) ξ)
local notation "u" => IsLocalization.Away.map (W) (V) (algebraMap (R) (Freq)) (r)
local notation "h" => IsLocalization.Away.map (U) (W) (algebraMap A (R)) ξ
local notation "i" => IsLocalization.Away.map (U) (V) (algebraMap A (Freq)) ξ
local notation "α" => (h) (IsLocalization.Away.invSelf (S := (U)) ξ) * algebraMap (R) (W) Polynomial.X
local notation "β" => (i) (IsLocalization.Away.invSelf (S := (U)) ξ) *
  algebraMap (Freq) (V) (algebraMap (R) (Freq) Polynomial.X)

private theorem inputProjection : (u).comp (h) = (i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ξ)
  apply RingHom.ext
  intro a
  change (u) ((h) (algebraMap A (U) a)) = (i) (algebraMap A (U) a)
  simp only [IsLocalization.Away.map,IsLocalization.map_eq]
  rw [← IsScalarTower.algebraMap_apply A (R) (Freq)]

/-- Restricting in the frequency coordinate fixes the input projection. -/
theorem frequencyOpen_inputProjection : Spec.map (CommRingCat.ofHom (u)) ≫ Spec.map (CommRingCat.ofHom (h)) =
    Spec.map (CommRingCat.ofHom (i)) := by
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (inputProjection ξ d)

/-- The restriction of the full phase is xy on the principal chart. -/
theorem frequencyOpen_phaseValue : (u) (α) = (β) := by
  rw [map_mul,show (u) ((h) _) = (i) _ from RingHom.congr_fun (inputProjection ξ d) _]
  simp only [IsLocalization.Away.map,IsLocalization.map_eq]

@[expose] def frequencyOpen_alg (k : Type) [CommRing k] [Algebra k A] : (W) →ₐ[k] (V) where
  __ := (u)
  commutes' c := by
    change (u) (algebraMap k (W) c) = algebraMap k (V) c
    rw [IsScalarTower.algebraMap_apply k (R) (W),IsScalarTower.algebraMap_apply k (Freq) (V)]
    simp only [IsLocalization.Away.map,IsLocalization.map_eq]
    rw [← IsScalarTower.algebraMap_apply k (R) (Freq)]

variable {k : Type} [Field k] [Fintype k] [Algebra k A] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    [ConnectedSpace (Spec (.of (Localization.Away (algebraMap A (Polynomial A) ξ))))]
    [ConnectedSpace (Spec (.of (Localization.Away (algebraMap A (Localization.Away d) ξ))))]
    (site : BigEtaleSite.{0})
    (sa : schemeSizeBelow site.cutoff (Spec (.of (Localization.Away (algebraMap A (Polynomial A) ξ)))))
    (sb : schemeSizeBelow site.cutoff (Spec (.of (Localization.Away (algebraMap A (Localization.Away d) ξ)))))
    (za : GeometricPoint (Spec (.of (Localization.Away (algebraMap A (Polynomial A) ξ)))))
    (zb : GeometricPoint (Spec (.of (Localization.Away (algebraMap A (Localization.Away d) ξ)))))
local notation "L₀" o:arg => artinSchreierLevelSheaf k (W) (α) Λ ψ site sa za o
local notation "L₁" o:arg => artinSchreierLevelSheaf k (V) (β) Λ ψ site sb zb o
local notation "pb" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "integrand" D:arg N:arg f:arg K:arg => ((etaleDerivedTensor.{0,0} Λ (Spec (.of D))).obj
  ((DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of D))) 0).obj N)).obj
  ((pb (Spec.map (CommRingCat.ofHom f))).obj K)
variable (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of (Localization.Away ξ)))))
    (z : GeometricPoint (Spec (.of (Polynomial A)))) (hd : IsUnit ((Spec.preimage z.hom).hom d)) (n : ℤ)
local notation "z₁" => frequencyOpen_point d z hd
local notation "H" D:arg => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of D))) n
local notation "j" => Spec.algebraMap (R) (W)
local notation "j₁" => Spec.algebraMap (Freq) (V)

/-- The actual original phase stalk on the full frequency line is the
original phase stalk on the chosen frequency open. -/
def frequencyOpen_phaseStalkIso (a : (finiteEtaleFiberFunctor za).obj (cover k (W) (α)))
    (b : (finiteEtaleFiberFunctor zb).obj (cover k (V) (β))) :
    (Scheme.pointSmallEtale z.hom).sheafFiber.obj ((H (R)).obj ((pf (j)).obj (integrand (W) (L₀ a) (h) K))) ≅
      (Scheme.pointSmallEtale (z₁).hom).sheafFiber.obj ((H (Freq)).obj ((pf (j₁)).obj (integrand (V) (L₁ b) (i) K))) := by
  let φ := frequencyOpen_alg ξ d k
  let e := (frequencyPhasePullback Λ ψ site sa sb za zb φ (α) (β) (frequencyOpen_phaseValue ξ d) a b).some
  let w := frequencyPhasePullbackTensor Λ (Spec.map (CommRingCat.ofHom (u))) (Spec.map (CommRingCat.ofHom (h)))
    (Spec.map (CommRingCat.ofHom (i))) (frequencyOpen_inputProjection ξ d) e K
  let O := (pf (j₁)) ⋙ (H (Freq)) ⋙ (Scheme.pointSmallEtale (z₁).hom).sheafFiber (A := ModuleCat.{1} Λ)
  exact frequencyOpen_stalkIso (r) d z hd Λ (integrand (W) (L₀ a) (h) K) n ≪≫ O.mapIso w

end DimensionGrowth.Fourier
