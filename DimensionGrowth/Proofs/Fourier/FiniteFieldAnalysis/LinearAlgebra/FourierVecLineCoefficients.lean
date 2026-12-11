/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveIntegralComparison
public import Mathlib.Algebra.CharP.CharAndCard

/-! Every affine chart used at infinity is a spectrum of a countable
ring. For finite coefficients the order-unit condition supplies a common
coefficient annihilator invertible on the base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard frequencyPlane_domain
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem countablePolynomial (A : Type) [CommRing A] [Countable A] : Countable (Polynomial A) :=
  Cardinal.mk_le_aleph0_iff.mp (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))

private theorem countableAway {A : Type} [CommRing A] [Countable A] (d : A) : Countable (Localization.Away d) :=
  Function.Surjective.countable (IsLocalization.mk'_surjective (S := Localization.Away d) (Submonoid.powers d))

private theorem countableRoot {A : Type} [CommRing A] [Countable A] (f : Polynomial A) : Countable (AdjoinRoot f) := by
  have := countablePolynomial A
  exact Function.Surjective.countable (AdjoinRoot.mk_surjective (g := f))

attribute [local instance] countablePolynomial countableAway countableRoot

private theorem sizeSpec (B : BigEtaleSite.{0}) (A : Type) [CommRing A] [Countable A] :
    schemeSizeBelow B.cutoff (Spec (.of A)) :=
  (schemeSizeBelow_spec_iff B.aleph0_lt_cutoff _).2 (Cardinal.mk_le_aleph0.trans_lt B.aleph0_lt_cutoff)

variable (k : Type) [Field k] [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ]
    (unit : IsUnit (Fintype.card k : Λ))

include unit in
/-- A finite coefficient ring whose residue-field order is invertible has
positive characteristic invertible in the residue field. -/
theorem vectorLine_annihilator : 0 < ringChar Λ ∧ IsUnit (ringChar Λ : k) ∧ (ringChar Λ : Λ) = 0 := by
  let p := ringChar k
  obtain ⟨n,hp,hq⟩ := FiniteField.card k p
  have : Fact p.Prime := ⟨hp⟩
  have hpow : IsUnit ((p : Λ) ^ (n : ℕ)) := by simpa only [hq,Nat.cast_pow] using unit
  have hu : IsUnit (p : Λ) := (isUnit_pow_iff n.2.ne').mp hpow
  have hnd := (isUnit_iff_not_dvd_char Λ p).mp hu
  exact ⟨Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite Λ _),
    isUnit_iff_ne_zero.mpr (fun h => hnd ((ringChar.spec k _).mp h)),CharP.cast_eq_zero Λ _⟩

attribute [local instance 2000] AddMonoidAlgebra.algebra
variable {D : Type} [CommRing D] [Algebra k D] [IsDomain D] [IsIntegrallyClosed D] [Countable D]
local notation "A" => Polynomial D
local notation "Plane" => Polynomial (Polynomial D)
local notation "μ" => Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) ((Polynomial.X : Plane) * Polynomial.C (Polynomial.X : A))).toRingHom)
local notation "f" => Spec.map (CommRingCat.ofHom (Polynomial.C : (A) →+* (Plane)))
local notation "a" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Polynomial.C : D →+* (A))))
variable (ψ : AddChar k Λ) (sum : ∑ t : k, ψ t = 0) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) (Polynomial.X : Polynomial k)))
local notation "L" => (etaleModuleInverseImage.{0,0} Λ (μ)).obj (affineLineArtinSchreierSheaf k Λ ψ B o)
local notation "tensor" => etaleModuleDerivedTensorRight Λ (L) (frequencyProjective_pairingExact (D := D) k Λ ψ B o)

include unit sum in
/-- The one-coordinate Fourier comparison over a countable normal integral parameter
algebra. The input on the relative line can depend on every parameter. -/
theorem vectorLine_polynomialComparison (cpt : CompactificationOf (Over.mk (f)))
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (A))))) :
    IsIso ((derivedLowerShriekToDirectImage.{0,0} Λ (f) cpt).app ((tensor).obj
      ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (a)).obj K))) := by
  obtain ⟨n,hp,hq⟩ := FiniteField.card k (ringChar k)
  have : Fact (ringChar k).Prime := ⟨hp⟩
  obtain ⟨pos,inv,zero⟩ := vectorLine_annihilator k Λ unit
  have pt (D : Type) [CommRing D] [Nontrivial D] : GeometricPoint (Spec (.of D)) :=
    GeometricPoint.ofPoint _ (Classical.arbitrary (PrimeSpectrum D))
  let para := (Polynomial.X : Polynomial D)
  let plane := Polynomial (Polynomial D)
  let W := Localization.Away (algebraMap (Polynomial D) plane para)
  have : IsDomain W := frequencyPlane_domain D
  exact frequencyProjective_pairingCompactToStar k (ringChar k) (n:ℕ) hq Λ ψ unit sum K (ringChar Λ) pos inv zero B
    (sizeSpec B _) (sizeSpec B _) (sizeSpec B _) (sizeSpec B _) (sizeSpec B _) (pt W) (sizeSpec B _) (pt plane) cpt o

section Parameters
variable (T : Type) [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Countable T] [Algebra k T]
local notation "ξ" => (Polynomial.X : Polynomial T)
local notation "P" => Polynomial (Polynomial T)
local notation "y" => (Polynomial.X : P)
local notation "r" => algebraMap (Polynomial T) (P) (ξ)
local notation "W" => Localization.Away (r)
local notation "U" => Localization.Away (ξ)
local notation "u" => IsLocalization.Away.map (U) (W) (algebraMap (Polynomial T) (P)) (ξ)
local notation "α" => (u) (IsLocalization.Away.invSelf (S := (U)) (ξ)) * algebraMap (P) (W) (y)
local notation "aev" => (Polynomial.aeval (R := k) (α))
local notation "phase" => Spec.map (CommRingCat.ofHom (aev).toRingHom)
local notation "v" => Spec.map (CommRingCat.ofHom (u))
local notation "j" => Spec.algebraMap (P) (W)
local notation "Z" => frequencyPlane_infinity T
local notation "Lψ" => (etaleModuleInverseImage.{0,0} Λ (phase)).obj (affineLineArtinSchreierSheaf k Λ ψ B o)

omit [IsDomain T] [IsIntegrallyClosed T] [Countable T] in
/-- Tensoring by the universal character along the relative reciprocal phase is exact. -/
theorem parameterLine_phaseExact : IsExactTensorRight Λ (Lψ) :=
  isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o))

local notation "G" K:arg => (etaleModuleDerivedTensorRight Λ (Lψ) (parameterLine_phaseExact k Λ ψ B o T)).obj
  ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (v)).obj K)

include unit sum in
/-- On a countable normal integral parameter algebra, the exact tensor by
the universal character pulled back along y/ξ has zero restriction at infinity
for every bounded-below input on the relative punctured line. -/
theorem parameterLine_infinityZero (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (U))))) :
    CategoryTheory.Limits.IsZero ((etaleModuleDerivedInverseImage.{0,0} Λ (Z)).obj
      ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (j)).obj (G K).obj)) := by
  obtain ⟨n,hp,hq⟩ := FiniteField.card k (ringChar k)
  have : Fact (ringChar k).Prime := ⟨hp⟩
  obtain ⟨pos,inv,zero⟩ := vectorLine_annihilator k Λ unit
  have : IsDomain (W) := frequencyPlane_domain T
  have conn (R : Type) [CommRing R] [IsDomain R] : ConnectedSpace (Spec (.of R)) := inferInstance
  have := conn (W)
  let z := GeometricPoint.ofPoint (Spec (.of (W))) (⟨⊥,inferInstance⟩ : PrimeSpectrum (W))
  obtain ⟨q⟩ := nonempty_finiteEtaleFiber_cover k (α) z
  let φ := (aev)
  let E := (frequencyPhasePullback Λ ψ B (schemeSizeBelow_spec_polynomial k B) (sizeSpec B (W))
    (affineLineOrigin k) z φ Polynomial.X (α) (Polynomial.aeval_X _) o q).some
  let i := (etaleModuleDerivedTensorRightIsoOfIso Λ E (parameterLine_phaseExact k Λ ψ B o T)
    (frequencyShift_exact k Λ ψ B (sizeSpec B (W)) z (α) q)).app
      ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (v)).obj K)
  have hz := frequencyPlane_exactInfinityZero (T := T) k (ringChar k) (n:ℕ) hq Λ ψ unit sum K (ringChar Λ)
    pos inv zero B (sizeSpec B _) (sizeSpec B _) (sizeSpec B _) (sizeSpec B _) (sizeSpec B _) z q
  exact hz.of_iso ((etaleModuleDerivedInverseImage.{0,0} Λ (Z)).mapIso
    ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (j)).mapIso (DerivedCategory.Plus.ι.mapIso i)))

include unit sum in
/-- The canonical extension-by-zero comparison for the relative one-coordinate
phase, with all chart size and base-point choices discharged. -/
theorem parameterLine_cleanComparison (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (U))))) :
    IsIso ((etaleModuleDerivedExtensionByZeroToDirectImagePlus.{0,0} Λ (j)).app (G K)) :=
  openComparison_of_unboundedBoundary Λ (Z) (j) (frequencyPlane_complement T) _
    (parameterLine_infinityZero k Λ unit ψ sum B o T K)

end Parameters

end DimensionGrowth.Fourier
