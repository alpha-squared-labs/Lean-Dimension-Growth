/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzRationalSpecializationRange
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitNearbySupport
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing

import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSmoothLocalAcyclicity

/-! SGA 7 I, 4.2–4.3 for the completed trait of a flat proper family over the
parameter line, using the singular locus of its own special fibre. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleCompactSections.HenselianPoint EtaleNearbyCycles ProjectivePencil EtaleSpecialization
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {Y : Scheme.{0}} (π : Y ⟶ Spec (.of (Polynomial k)))
  [IsProper π] [Flat π] (z : AlgebraicClosure k)
local notation "κ" => AlgebraicClosure k
local notation "D" => PowerSeries (κ)
local notation "Tz" => trait (k := k) z
local notation "XT" => pullback π (Tz)
local notation "iT" => traitSpecialMember π z
local notation "η" => traitGenericParameter (Ω := (κ))
local notation "jT" => pullback.snd (η).hom (pullback.snd π (Tz))
local notation "Uη" => pullback (η).hom (pullback.snd π (Tz))
local notation "binaryC" a:arg => (constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} ℤ_[2])).obj
  ((coefficientTower 2).obj (op a))
local notation "Z" => (pullback π (pencilFieldParameter (k := k) z) : Scheme.{0})
variable {p : ℕ} [Fact p.Prime] [CharP k p] (odd : p ≠ 2)

include odd in
/-- Positive nearby cycles at binary precision have support of dimension at most n−q
on the geometric special member when the geometric generic member has dimension at most n. -/
theorem flatPencil_binary_nearbySupport (a n q : ℕ) (positive : 0 < q)
    (dim : topologicalKrullDim (Uη : Scheme.{0}) ≤ n) :
    supportDimLE ((nearby (jT) (iT) (binaryC a)).homology (q : ℤ)) ((n : ℤ) - q) := by
  let h := pullback.snd (π) (Tz)
  have : Flat h := MorphismProperty.pullback_snd _ _ ‹Flat (π)›
  have : LocallyOfFiniteType h := MorphismProperty.pullback_snd _ _ inferInstance
  let e : IsLocalRing.ResidueField (D) ≃+* (κ) := PowerSeries.residueFieldOfPowerSeries
  have : CharP (IsLocalRing.ResidueField (D)) p := (e.toRingHom.charP_iff e.injective p).mpr inferInstance
  have : IsClosedImmersion (traitClosedParameter (Ω := (κ))) := by
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom e.toRingHom)) := IsClosedImmersion.spec_of_surjective _ e.surjective
    have : IsClosedImmersion (localClosedPoint (.of (D))) :=
      IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (IsLocalRing.residue (D))) (IsLocalRing.residue_surjective (R := (D)))
    change IsClosedImmersion (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ localClosedPoint (.of (D)))
    infer_instance
  have : IsClosedImmersion (iT) := MorphismProperty.of_isPullback (P := @IsClosedImmersion) (traitSpecialMember_isPullback (π) z).flip inferInstance
  have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).mpr odd.symm
  have unit : IsUnit (p : ℤ_[2]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr cp)
  let S := constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} ℤ_[2])
  have sq := IsPullback.of_hasPullback (η).hom h
  have generic : (η).hom = Spec.map (CommRingCat.ofHom
      ((algebraMap (FractionRing (D)) (AlgebraicClosure (FractionRing (D)))).comp (algebraMap (D) (FractionRing (D))))) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    rfl
  have square := (congrArg (fun u ↦ IsPullback (pullback.fst (η).hom h) (jT) u h) generic).mp sq
  apply trait_nearby_supportDimLE (D) h _ (jT) square (iT) odd unit
    (pullback.snd (π) (pencilFieldParameter (k := k) z)) _ (binaryC a) (a+1)
    (coefficientAnnihilator_map S (coefficientTower_annihilator 2 a)) n q dim positive
  intro y
  change ((iT) ≫ h) y = _
  rw [(traitSpecialMember_isPullback (π) z).w, Scheme.Hom.comp_apply]
  exact (congrArg traitClosedParameter (Subsingleton.elim _ default)).trans traitClosedParameter_apply

include odd in
/-- The geometric finite-level specialization range, using a bound on the singular
locus of this member. This applies equally to a pencil presented by homogeneous equations. -/
theorem flatPencil_binary_specialization (a n d : ℕ) (hd : d ≤ n)
    (bound : topologicalKrullDim (singularLocus (Z)) ≤ d)
    (dim : topologicalKrullDim (Uη : Scheme.{0}) ≤ n) :
    Function.Surjective (globalSpecialization (jT) (iT) (binaryC a) ((n : ℤ)+d+1)) ∧
      ∀ b : ℤ, (n : ℤ)+d+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (binaryC a) b) := by
  let h := pullback.snd π (pencilFieldParameter (k := k) z)
  have : CompactSpace (Z) := QuasiCompact.compactSpace_of_compactSpace h
  have : NeZero (2 : κ) := ⟨Ring.two_ne_zero (by rwa [ringChar.eq (κ) p])⟩
  have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).mpr odd.symm
  have acyclic : IsUniversallyLocallyAcyclic (π.smoothLocus.ι ≫ π) := by
    let := smooth_on_smoothLocus π
    exact universallyLocallyAcyclic_of_smooth _
  let V (q : ℤ) := (vanishing (jT) (iT) (binaryC a)).homology q
  have singular (q : ℤ) : supportDimLE (V q) d :=
    supportDimLE_of_singularLocus h _ d bound (fun x hx ↦
      geometricTrait_regular_vanishing_adic π z 2 acyclic (.inr (ringChar.eq (κ) p ▸ cp)) a x hx q)
  refine globalSpecialization_range_of_support (jT) (iT) (binaryC a) n d (by omega) ?_ (fun q _ ↦ singular q) ?_
  · intro q hq
    by_cases pos : 0 < q
    · lift q to ℕ using pos.le
      exact positive_support_of_nearby (jT) (iT) (binaryC a) q (by omega) _
        (flatPencil_binary_nearbySupport π z odd a n q (by omega) dim)
    · intro x hx
      obtain ⟨r, dimx, low⟩ := singular q x hx
      exact ⟨r,dimx,by omega⟩
  · intro q r degree support high
    let S := constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} ℤ_[2])
    let last : IsTerminal (baseObject (XT)) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ w ↦ eq_toBase w)
    have : S.Additive := (constantSheafAdj _ _ last).left_adjoint_additive
    have killed := vanishingCohomology_annihilator (jT) (iT) (binaryC a) (2^(a+1))
      (coefficientAnnihilator_map S (coefficientTower_annihilator 2 a)) q
    apply supportedModuleExt_vanish_of_annihilatorBound h (V q) _ r degree killed support high
    intro W _ _ v _ hdim
    simpa only [two_mul] using fourierGeometricQcqsVanishing r v hdim (a+1)

end DimensionGrowth.Katz
