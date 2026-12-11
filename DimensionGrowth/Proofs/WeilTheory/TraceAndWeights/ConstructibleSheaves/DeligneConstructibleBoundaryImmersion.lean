/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryChart
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryTwists
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! The closed term used in the arithmetic trace calculation embeds into
the ambient unit chart as precisely the whole complement of the open. -/
@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem awayMap_ker {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : R) :
    RingHom.ker (IsLocalization.Away.map (Localization.Away g) (Localization.Away (f g)) f g) =
      (RingHom.ker f).map (algebraMap _ (Localization.Away g)) := by
  ext x
  obtain ⟨r,s,rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g) x
  rw [RingHom.mem_ker,IsLocalization.Away.map,IsLocalization.map_mk',IsLocalization.mk'_eq_zero_iff,
    IsLocalization.mk'_mem_map_algebraMap_iff]
  constructor
  · rintro ⟨⟨_,n,rfl⟩,h⟩
    refine ⟨g^n,⟨n,rfl⟩,?_⟩
    simpa only [RingHom.mem_ker,map_mul,map_pow] using h
  · rintro ⟨_,⟨n,rfl⟩,h⟩
    refine ⟨⟨(f g)^n,n,rfl⟩,?_⟩
    simpa only [RingHom.mem_ker,map_mul,map_pow] using h

section Away
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : R) (h : S) (e : f g = h)
def awayMapOfEq : Localization.Away g →+* Localization.Away h :=
  e ▸ IsLocalization.Away.map (Localization.Away g) (Localization.Away (f g)) f g
theorem awayMapOfEq_class (r : R) :
    awayMapOfEq f g h e (algebraMap _ (Localization.Away g) r) = algebraMap _ (Localization.Away h) (f r) := by
  subst h
  exact IsLocalization.map_eq (M := .powers g) (T := .powers (f g))
    (fun x ⟨n,hn⟩ ↦ ⟨n,(map_pow f g n).symm.trans (congrArg f hn)⟩) r
theorem awayMapOfEq_surjective (hf : Function.Surjective f) : Function.Surjective (awayMapOfEq f g h e) := by
  subst h
  apply (IsLocalization.Away.map_surjective_iff _ _ _ _).mpr
  intro a
  obtain ⟨b,rfl⟩ := hf a
  exact ⟨b,0,by simp⟩
theorem awayMapOfEq_ker : RingHom.ker (awayMapOfEq f g h e) = (RingHom.ker f).map (algebraMap _ (Localization.Away g)) := by
  subst h
  exact awayMap_ker f g
end Away

variable {F : Type} [Field F] {n : ℕ} (I J : Ideal (Poly F n)) (inc : I ≤ J) (Q : Poly F n)
local notation "R₀" => Localization.Away (Ideal.Quotient.mk I Q)
local notation "R₁" => Localization.Away (Ideal.Quotient.mk J Q)
local notation "π₀" => Ideal.Quotient.mk I
local notation "π₁" => Ideal.Quotient.mk J
local notation "φ" => Ideal.Quotient.factor inc

def boundaryQuotientMap (inc : I ≤ J) (Q : Poly F n) :
    Localization.Away (Ideal.Quotient.mk I Q) →+* Localization.Away (Ideal.Quotient.mk J Q) :=
  awayMapOfEq (Ideal.Quotient.factor inc) (Ideal.Quotient.mk I Q) (Ideal.Quotient.mk J Q) (Ideal.Quotient.factor_mk inc Q)

theorem boundaryQuotientMap_class (P : Poly F n) :
    boundaryQuotientMap I J inc Q (principalPolynomialClass I Q P) = principalPolynomialClass J Q P :=
  awayMapOfEq_class (φ) ((π₀) Q) ((π₁) Q) _ ((π₀) P)

theorem boundaryQuotientMap_surjective : Function.Surjective (boundaryQuotientMap I J inc Q) :=
  awayMapOfEq_surjective (φ) ((π₀) Q) ((π₁) Q) _ (Ideal.Quotient.factor_surjective inc)

theorem boundaryQuotientMap_ker : RingHom.ker (boundaryQuotientMap I J inc Q) = J.map (localizedPolynomialMap I Q) := by
  have k : (RingHom.ker (φ)).comap (π₀) = J := by
    ext f
    exact Ideal.Quotient.eq_zero_iff_mem
  have factor : RingHom.ker (φ) = J.map (π₀) := by
    exact (Ideal.map_comap_of_surjective (π₀) Ideal.Quotient.mk_surjective _).symm.trans (congrArg (Ideal.map (π₀)) k)
  rw [boundaryQuotientMap,awayMapOfEq_ker,factor,Ideal.map_map]
  rfl

instance : IsClosedImmersion (Spec.map (CommRingCat.ofHom (boundaryQuotientMap I J inc Q))) :=
  IsClosedImmersion.spec_of_surjective _ (boundaryQuotientMap_surjective I J inc Q)

/-- This is the precise range-complement condition in the étale
localization exact sequence of Stacks, for the arithmetic affine boundary
with the two original polynomial functions. -/
theorem boundaryQuotientMap_complement :
    Set.range (equationExterior (localizedPolynomialMap I Q) J).ι.base =
      (Set.range (Spec.map (CommRingCat.ofHom (boundaryQuotientMap I J inc Q))).base)ᶜ := by
  rw [Scheme.Opens.range_ι]
  change _ = (Set.range (PrimeSpectrum.comap (boundaryQuotientMap I J inc Q)))ᶜ
  rw [range_comap_of_surjective _ _ (boundaryQuotientMap_surjective I J inc Q),boundaryQuotientMap_ker]
  rfl

end DimensionGrowth.Deligne
