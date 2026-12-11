/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierShiftedPhaseBoundary
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseCoboundary
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftCoordinates
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftPuncture

/-! The translated phase has zero ordinary derived boundary stalk on the open containing frequency zero. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option maxRecDepth 4096
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "r₀" => algebraMap A (R) ξ
local notation "W" => Localization.Away (r₀)
local notation "U" => Localization.Away ξ
local notation "y" => infinityOrdinaryFrequency A
local notation "x" => (IsLocalization.Away.algebraMap_isUnit (S := (W)) (r₀)).unit
local notation "hx" => (IsLocalization.Away.algebraMap_isUnit (S := (W)) (r₀)).unit_spec.symm
local notation "yW" => Units.map (algebraMap (R) (W)).toMonoidHom (y)
local notation "r" => ((x⁻¹ * (yW) : (W)ˣ):(W))
local notation "j" => Spec.algebraMap A (U)
local notation "j₀" => Spec.algebraMap (R) (W)

variable (k : Type) [Field k] [Fintype k] [Algebra k A] [Nontrivial (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ))]
variable (p e : ℕ) (size : Fintype.card k = p^e)
local notation "T" => InfinityVariableFiniteRing (p^e) ξ
local notation "C" => siteObject k (r) (finiteEtale_fibre k (W) (r)).1
local notation "g" => (C).hom
local notation "h" => phasePunctureProjection ξ
local notation "v" => (g) ≫ (h)
variable [IsDomain A] [Fact p.Prime] [CharP A p] (two : 2 ≤ p^e) (Λ : Type) [CommRing Λ]
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
variable (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (CommRingCat.of (Localization.Away ξ)))))
local notation "R₁" => Localization.Away (Polynomial.X + 1 : Polynomial A)
local notation "V₁" => Localization.Away (algebraMap A (R₁) ξ)
local notation "v₁" => Spec.map (CommRingCat.ofHom (frequencyShiftPuncture ξ).toRingHom)
local notation "j₁" => Spec.algebraMap (R₁) (V₁)

variable (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0)
    (l : ℤ) (lo : K.IsGE l) (z : GeometricPoint (Spec (CommRingCat.of (Localization.Away (Polynomial.X + 1 : Polynomial A)))))
    (zero : (Spec.preimage z.hom).hom (algebraMap A (Localization.Away (Polynomial.X + 1 : Polynomial A)) ξ) = 0) (n : ℤ)
local notation "pt" => (Scheme.pointSmallEtale z.hom).sheafFiber (A := ModuleCat.{1} Λ)
local notation "H" => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of (R₁)))) n

section Phase
variable [Finite Λ] [IsIntegral (Spec (CommRingCat.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ))))]
    [IsNormal (Spec (CommRingCat.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ))))]
local notation "K₀" K':arg => (pb (h)).obj K'
local notation "S₀" => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of (W)))) 0
local notation "T₀" => etaleDerivedTensor.{0,0} Λ (Spec (.of (W)))
variable (ψ : AddChar k Λ) (order : IsUnit (Fintype.card k : Λ)) (sum : ∑ a : k, ψ a = 0)
    (site : BigEtaleSite.{0}) (small : schemeSizeBelow site.cutoff (Spec (CommRingCat.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ)))))
    (x₀ : GeometricPoint (Spec (CommRingCat.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ)))))
local notation "M" o:arg => (((T₀).obj ((S₀).obj (Stacks.ArtinSchreier.artinSchreierLevelSheaf
  k (W) (r) Λ ψ site small x₀ o))).obj (K₀ K))

local notation "X₁" => frequencyShiftInputMap ξ (IsLocalization.Away.invSelf (S := (U)) ξ)
local notation "Y₁" => algebraMap (R₁) (V₁) (algebraMap (Polynomial A) (R₁) Polynomial.X)
local notation "h₁" => Spec.map (CommRingCat.ofHom (frequencyShiftInputMap ξ))
local notation "g₁" => ((X₁) * ((Y₁) + 1))
local notation "s₁" => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of (V₁)))) 0
local notation "T₁" => etaleDerivedTensor.{0,0} Λ (Spec (.of (V₁)))
variable [ConnectedSpace (Spec (CommRingCat.of (Localization.Away (algebraMap A
  (Localization.Away (Polynomial.X + 1 : Polynomial A)) ξ))))] (small₁ : schemeSizeBelow site.cutoff
  (Spec (CommRingCat.of (Localization.Away (algebraMap A (Localization.Away (Polynomial.X + 1 : Polynomial A)) ξ)))))
  (x₁ : GeometricPoint (Spec (CommRingCat.of (Localization.Away (algebraMap A (Localization.Away
    (Polynomial.X + 1 : Polynomial A)) ξ)))))
include size two pos unit van lo zero order sum small in
/-- On an input carrying a root of the negative reciprocal phase, the
original unshifted integrand also vanishes along the boundary on D(y+1). -/
theorem frequencyShift_boundary_of_inputRoot (a : Localization.Away ξ)
    (ha : a ^ Fintype.card k - a = -IsLocalization.Away.invSelf (S := Localization.Away ξ) ξ)
    (o : (finiteEtaleFiberFunctor x₁).obj (Stacks.ArtinSchreier.cover k (V₁) ((X₁) * (Y₁)))) :
    IsZero ((pt).obj ((H).obj ((pf (j₁)).obj (((T₁).obj ((s₁).obj (Stacks.ArtinSchreier.artinSchreierLevelSheaf
      k (V₁) ((X₁) * (Y₁)) Λ ψ site small₁ x₁ o))).obj ((pb (h₁)).obj K))))) := by
  let f := frequencyShiftInputMap ξ
  have ah : (f a) ^ Fintype.card k - (f a) = -(X₁) := by
    simpa only [map_sub,map_pow,map_neg] using congrArg f ha
  obtain ⟨q⟩ := Stacks.ArtinSchreier.nonempty_finiteEtaleFiber_cover k (g₁) x₁
  obtain ⟨e'⟩ := frequencyShift_coboundary k (V₁) Λ ψ site small₁ (X₁) (Y₁) x₁ (f a) ah q o
  let O := (s₁) ⋙ (T₁).flip.obj ((pb (h₁)).obj K) ⋙ (pf (j₁)) ⋙ (H) ⋙ (pt)
  have hz := frequencyShift_phaseBoundary ξ k p e size two Λ K N pos unit van l lo z zero n ψ order sum
    site small small₁ x₁ q
  exact hz.of_iso (O.mapIso e').symm
end Phase
end DimensionGrowth.Fourier
