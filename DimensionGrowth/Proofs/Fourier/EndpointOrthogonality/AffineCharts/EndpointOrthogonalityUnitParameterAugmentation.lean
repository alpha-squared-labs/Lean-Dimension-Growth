/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularUnitLineGroups
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveLineCoefficientStalk
import all DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleCharacter

/-! The augmentation action on the universal unit-pivot family at each
precision, prior to specialization of the group ring. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleBaseChange ArtinSchreierTwist
open ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] geometricGerm_henselian HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k A : Type) [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (odd : ringChar k ≠ 2) (n : ℕ)
local notation "T" A':arg => standardLineProjectiveCompactification A'
local notation "W" => standardLineBaseCompactification k A (T k)
local notation "g" => Spec.algebraMap k A
local notation "B" => Spec (.of A)
local notation "R" => ZMod (2^n)
local notation "L" => Level k n
local notation "M" => ModuleCat.{0} (L)
local notation "χ" => universal k (R)
local notation "F" A':arg => characterSheaf (X : Polynomial A') (finiteEtale_fibre k (Polynomial A') X).1 (χ)
local notation "G" => (extensionByZero (T k).j (L)).obj (F k)
local notation "V" d:arg => (chartCompactHigherImage (W) (L) d).obj (F A)
local notation "Φ" x:arg => (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber (A := M)
local notation "Ω" x:arg => AlgebraicClosure (IsLocalRing.ResidueField (etaleCartierRingGerm (geometricPoint x)))
local notation "φ" x:arg => (Spec.preimage (fourierGermAlgebraicPoint (geometricPoint x) ≫ (g))).hom

/-- Taking a small étale stalk preserves coefficient-linear combinations. -/
theorem moduleSheafFibreLinear {S : Scheme.{0}} (Λ : Type) [CommRing Λ]
    (P : S.smallEtaleTopology.Point) : (P.sheafFiber (A := ModuleCat.{0} Λ)).Linear Λ :=
  ⟨fun f r ↦ fibre_smul Λ S P r f.hom⟩

private def regularUnit_stalkCoordinates (x : (B)) (d : ℕ) :
    letI : Algebra k (Ω x) := (φ x).toAlgebra
    ↑((Φ x).obj (V d)) ≃+ compactCohomology (T (Ω x)).j (F (Ω x)) d := by
  letI : Algebra k (Ω x) := (φ x).toAlgebra
  have ann : ((2^n : ℕ) : (L)) = 0 := by rw [← map_natCast (algebraMap (R) (L)), ZMod.natCast_self, map_zero]
  let sq := IsPullback.of_hasPullback (T k).p (g)
  let H := (push (W).p (L)).rightDerived d
  let e := (Φ x).mapIso (H.mapIso (standardLineCompactPullback k A (T k) (χ)).symm)
  let co := sheafCompose (T (Ω x)).Xbar.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ d
  exact e.toLinearEquiv.toAddEquiv.trans ((projectiveLineCoefficientStalk k (g) sq (2^n) ann (G) x d).trans
    (co.mapIso (standardLineFieldCompactPullback k (Ω x) (χ))).addCommGroupIsoToAddEquiv)

include odd in
/-- Every geometric top stalk of the original universal unit coefficient
is cyclic of order 2^n, over an arbitrary affine parameter algebra. -/
@[no_expose] def regularUnitParameter_topStalk (x : (B)) : ↑((Φ x).obj (V 2)) ≃+ R := by
  letI : Algebra k (Ω x) := (φ x).toAlgebra
  have : NeZero (2 : Ω x) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Ω x))).mpr (Ring.two_ne_zero odd)⟩
  exact (regularUnit_stalkCoordinates k A n x 2).trans
    ((standardLine_one_compactCohomology (Ω x) (χ) 2).symm.trans (regularUnit_top (Ω x) k n))

include odd in
/-- The complete normalized relative group-ring family is concentrated in degree two. -/
theorem regularUnitParameter_off (d : ℕ) (off : d ≠ 2) : IsZero (V d) := by
  apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
  intro x
  letI : Algebra k (Ω x) := (φ x).toAlgebra
  have : NeZero (2 : Ω x) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Ω x))).mpr (Ring.two_ne_zero odd)⟩
  have := regularUnit_off (Ω x) k n d off
  exact ModuleCat.isZero_iff_subsingleton.mpr
    ((regularUnit_stalkCoordinates k A n x d).trans (standardLine_one_compactCohomology (Ω x) (χ) d).symm).injective.subsingleton

include odd in
/-- The augmentation ideal annihilates the relative top sheaf: each
additive group element acts as the identity on the entire parameter. -/
theorem regularUnitParameter_scalar (a : k) : (χ) a • 𝟙 (V 2) = 𝟙 (V 2) := by
  apply EtaleLinearHom.geometricStalks_conservative.jointlyFaithful.map_injective
  intro x
  let P := Scheme.pointSmallEtale (geometricPoint x)
  change P.presheafFiber.map ((χ) a • 𝟙 (V 2).obj) = P.presheafFiber.map (𝟙 (V 2).obj)
  rw [fibre_smul,P.presheafFiber.map_id]
  apply ModuleCat.hom_ext
  ext z
  exact twoPowerCyclic_character_fixed (regularUnitParameter_topStalk k A odd n x) (χ) odd a z

end DimensionGrowth.EndpointOrthogonality
