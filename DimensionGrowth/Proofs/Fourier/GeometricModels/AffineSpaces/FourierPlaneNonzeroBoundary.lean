/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhasePunctureVanishing
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhasePunctureDeck

/-! The invertible-frequency boundary theorem in the coordinates and phase
used by restriction from the full frequency line. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "c" => algebraMap A (R) ξ
local notation "W" => Localization.Away (c)
local notation "U" => Localization.Away ξ
local notation "ι" => algebraMap (R) (W)
local notation "h" => IsLocalization.Away.map (U) (W) (algebraMap A (R)) ξ
local notation "β" => (h) (IsLocalization.Away.invSelf (S := (U)) ξ) *
  (ι) (algebraMap (Polynomial A) (R) Polynomial.X)
local notation "v" => (IsLocalization.Away.algebraMap_isUnit (S := (W)) (c)).unit
local notation "y" => Units.map (ι).toMonoidHom (infinityOrdinaryFrequency A)
local notation "old" => (((v)⁻¹ * (y) : (W)ˣ) : (W))

private theorem oldPhase : (old) = (β) := by
  have a : ((v) : (W)) = (h) (algebraMap A (U) ξ) := by
    rw [(IsLocalization.Away.algebraMap_isUnit (S := (W)) (c)).unit_spec]
    simp only [IsLocalization.Away.map,IsLocalization.map_eq]
  have inv : (↑((v)⁻¹) : (W)) = (h) (IsLocalization.Away.invSelf (S := (U)) ξ) := by
    apply (v).isUnit.mul_right_inj.mp
    rw [Units.mul_inv,a,← map_mul,IsLocalization.Away.mul_invSelf,map_one]
  rw [Units.val_mul, inv]
  change _ * (ι) (infinityOrdinaryFrequency A : (R)) = _
  have hy : (infinityOrdinaryFrequency A : (R)) = algebraMap (Polynomial A) (R) Polynomial.X :=
    (IsLocalization.Away.algebraMap_isUnit (S := (R)) (Polynomial.X : Polynomial A)).unit_spec
  rw [hy]

variable (k : Type) [Field k] [Fintype k] [Algebra k A] [Nontrivial (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ))]
    (p e : ℕ) (size : Fintype.card k = p^e) [IsDomain A] [Fact p.Prime] [CharP A p]
    (two : 2 ≤ p^e) (Λ : Type) [CommRing Λ] [Finite Λ]
    (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of (Localization.Away ξ)))))
    (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0) (l : ℤ) (lo : K.IsGE l)
    (z : GeometricPoint (Spec (.of (InfinityFrequencyRing A)))) (zero : (Spec.preimage z.hom).hom (algebraMap A (InfinityFrequencyRing A) ξ) = 0)
    (n : ℤ) [IsIntegral (Spec (.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ))))]
    [IsNormal (Spec (.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ))))]
    (ψ : AddChar k Λ) (order : IsUnit (Fintype.card k : Λ)) (sum : ∑ a : k, ψ a = 0)
    (site : BigEtaleSite.{0}) (small : schemeSizeBelow site.cutoff (Spec (.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ)))))
    (za : GeometricPoint (Spec (.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ)))))
local notation "pb" => etaleModuleDerivedInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom (h)))
local notation "pf" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (Spec.algebraMap (R) (W))
local notation "pt" => (Scheme.pointSmallEtale z.hom).sheafFiber (A := ModuleCat.{1} Λ)
local notation "H" => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of (R)))) n
local notation "s" => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of (W)))) 0
local notation "T" => etaleDerivedTensor.{0,0} Λ (Spec (.of (W)))

include size two pos unit van lo zero order sum in
/-- The restriction of xy from the full frequency line has vanishing boundary on D(y). -/
theorem frequencyOpen_nonzeroBoundary (o : (finiteEtaleFiberFunctor za).obj (cover k (W) (β))) :
    IsZero ((pt).obj ((H).obj ((pf).obj (((T).obj ((s).obj
      (artinSchreierLevelSheaf k (W) (β) Λ ψ site small za o))).obj ((pb).obj K))))) := by
  have hh := phasePuncture_boundary_vanishes ξ k p e size two Λ K N pos unit van l lo z zero n ψ order sum site small za
  rw [oldPhase ξ] at hh
  exact hh o
end DimensionGrowth.Fourier
