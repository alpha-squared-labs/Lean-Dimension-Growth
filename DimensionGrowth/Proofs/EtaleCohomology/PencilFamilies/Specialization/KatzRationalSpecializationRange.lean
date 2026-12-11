/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyPrimeSupport
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicStalkFiniteness
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperCoefficientFiniteness
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzClosedFibreRestriction
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzTraitSpecializationRange

/-! Katz, Theorem 13, p. 885. Rational specialization on the original binary
tower for singular support of dimension at most one. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Ample Stacks.TensorPowers Stacks.GradedSections Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleNearbyCycles ProjectivePencil
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open EtaleSpecialization
attribute [local instance] HasDerivedCategory.standard
variable {k : Type} [Field k] {W : Scheme.{0}} (g : W ⟶ Spec (.of k)) [IsProper g]
  (hf : IsProjectiveMorphism g) (A : W.Modules) [IsInvertibleModule W A] (amp : IsAmple W A)
  (m : ℕ) (L : powSections A 1) (G : powSections A m) (H : Γ(natTensorPow A (1+m), ⊤))
  (z : AlgebraicClosure k)
local notation "π" => intrinsicTotalProjection g A m L G H
local notation "Tz" => trait (k := k) z
local notation "XT" => pullback (π) (Tz)
local notation "iT" => traitSpecialMember (π) z
local notation "jT" => pullback.snd (traitGenericParameter (Ω := AlgebraicClosure k)).hom (pullback.snd (π) (Tz))
local instance rationalPencilProjectionProper : IsProper (π) := intrinsicTotalProjection_proper g A m L G H

variable
    (geom : IsIntegral (pullback g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) : Scheme) ∨
      (IsCohenMacaulay W ∧ ∀ D ∈ irreducibleComponents W, topologicalKrullDim D = topologicalKrullDim W))
    (pos : 0 < topologicalKrullDim W)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection W _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set W) + 1 < topologicalKrullDim W)
local notation "η" => traitGenericParameter (Ω := AlgebraicClosure k)
local notation "Uη" => pullback (η).hom (pullback.snd (π) (Tz))
local notation "binaryC" a:arg => (constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} ℤ_[2])).obj
  ((coefficientTower 2).obj (Opposite.op a))
local notation "levels" q:arg => directImageTower 2 (π) q
local notation "Z" => geometricPencilFibre g A m L G H z
local notation "specialize" => specializationAt (k := k) z

/-- The actual finite-level ranges on the completed pencil and finiteness
of a single mod-two group suffice to pass to rational geometric stalks. -/
theorem geometricPencil_binary_rationalSpecialization_of_finiteLevels
    (pbc : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f],
      Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} f)
    (n d : ℕ)
    (finite : Finite (Sheaf.H.{0} ((constantSheaf (Z).smallEtaleTopology AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ZMod 2))) (n+d+1)))
    (hr : ∀ a : ℕ, Function.Surjective (globalSpecialization (jT) (iT) (binaryC a) ((n:ℤ)+d+1)) ∧
      ∀ b : ℤ, (n:ℤ)+d+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (binaryC a) b)) :
    Function.Surjective (rationalStalkMap 2 (levels (n+d+1)) (specialize)) ∧
      ∀ q : ℕ, n+d+1 < q → IsIso (rationalStalkMap 2 (levels q) (specialize)) := by
  have : IsProper (pullback.snd (π) (Tz)) := MorphismProperty.pullback_snd _ _ inferInstance
  apply rationalSpecializationAt_range_of_trait (π) z 2 (pbc _) (pbc _) (n+d+1)
  · intro a
    have := EtaleBaseChange.finite_stalkTower_of_prime (π) (pencilFieldParameter (k := k) z) 2 (pbc _) _ finite a
    let e := (GrothendieckTopology.Point.sheafFiberIso (closedEtalePointEvaluationIso (k := k) z)
      (ModuleCat.{0} ℤ_[2])).app ((levels (n+d+1)).obj a)
    exact Finite.of_equiv _ e.toLinearEquiv.toEquiv.symm
  · intro a
    have h := (hr a.unop).1
    have degree : (n : ℤ) + d + 1 = ((n+d+1 : ℕ) : ℤ) := by omega
    rw [degree] at h
    exact h
  · intro a q hq
    apply (hr a.unop).2 q
    exact_mod_cast hq

include hf amp geom pos base in
/-- On the original pencil the rational stalk map is surjective in degree
n+d+1 and invertible above it. For d=1 the only additional nearby-cycle
support estimate is the one in degree n at the first precision. Finiteness is required only
for one ordinary cohomology group of the special fibre modulo two. -/
theorem geometricPencil_binary_rationalSpecialization_of_criticalSupport
    (pbc : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f],
      Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} f)
    (invertible : ringChar k = 0 ∨ Nat.Coprime 2 (ringChar k)) (n d : ℕ) (hd : d ≤ n) (small : d ≤ 1)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (dim : topologicalKrullDim (Uη : Scheme.{0}) ≤ n)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (topSupport : d = 1 → 0 < n → supportDimLE ((nearby (jT) (iT) (binaryC 0)).homology (n : ℤ)) 0)
    (finite : Finite (Sheaf.H.{0} ((constantSheaf (Z).smallEtaleTopology AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of (ZMod 2))) (n+d+1))) :
    Function.Surjective (rationalStalkMap 2 (levels (n+d+1)) (specialize)) ∧
      ∀ q : ℕ, n+d+1 < q → IsIso (rationalStalkMap 2 (levels q) (specialize)) := by
  apply geometricPencil_binary_rationalSpecialization_of_finiteLevels g A m L G H z pbc n d finite
  intro a
  exact geometricPencilTrait_binary_specialization_of_criticalSupport g hf A amp m L G H z geom pos base a
    invertible n d hd small bound dim acyclic (fun hd hn ↦
      nearbySupport_of_firstLevel (jT) (iT) 2 n 0 (topSupport hd hn) a)

include hf amp geom pos base in
/-- For the actual special fibre, Stacks 0GLH at the single ring ℤ/2 gives
the finiteness used in the rational specialization range of Katz, Theorem 13. -/
theorem geometricPencil_binary_rationalSpecialization_of_stacks0GLH
    (pbc : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f],
      Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} f)
    (fin : EtaleBaseChange.CompactFinitenessBoundedBelow (ZMod 2))
    (invertible : ringChar k = 0 ∨ Nat.Coprime 2 (ringChar k)) (n d : ℕ) (hd : d ≤ n) (small : d ≤ 1)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (dim : topologicalKrullDim (Uη : Scheme.{0}) ≤ n)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (topSupport : d = 1 → 0 < n → supportDimLE ((nearby (jT) (iT) (binaryC 0)).homology (n : ℤ)) 0) :
    Function.Surjective (rationalStalkMap 2 (levels (n+d+1)) (specialize)) ∧
      ∀ q : ℕ, n+d+1 < q → IsIso (rationalStalkMap 2 (levels q) (specialize)) := by
  let s := pencilFieldParameter (k := k) z
  have : IsProper (pullback.snd (π) s) := MorphismProperty.pullback_snd _ _ inferInstance
  apply geometricPencil_binary_rationalSpecialization_of_criticalSupport g hf A amp m L G H z
    geom pos base pbc invertible n d hd small bound dim acyclic topSupport
  exact EtaleBaseChange.finite_properConstant_of_stacks0GLH (pullback.snd (π) s)
    (ModuleCat.of (ZMod 2) (ZMod 2)) 2 (by decide) (ZMod.natCast_self 2) fin (n+d+1)

end DimensionGrowth.Katz
