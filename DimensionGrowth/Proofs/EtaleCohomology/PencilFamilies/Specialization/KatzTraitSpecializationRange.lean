/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzAdicTraitFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyBinaryAffine
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleBinaryCurveSupport
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSupportedCohomologyDimension
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCohomologyBound
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzSingularSpecialization
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilStalkSpecialization
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzIntrinsicPencilSingular
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzSingularHyperplaneCut

/-! Katz, Theorem 13, p. 885, and SGA 7 I, 4.2–4.3. The geometric
specialization range on the actual completed trait of the intrinsic pencil. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Ample Stacks.TensorPowers Stacks.GradedSections Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleNearbyCycles ProjectivePencil
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard HasExt.standard

private theorem sectionSupport {W : Scheme.{0}} (A : W.Modules) [IsInvertibleModule W A] (s : Γ(A, ⊤)) :
    ((intrinsicSectionIdeal A s).support : Set W) = (nonvanishingLocus A s)ᶜ := by
  ext x
  exact Classical.not_not.symm.trans (not_congr (nonvanishing_iff_outside_section A s x)).symm

private theorem dim_add_two_of_lt {a b : WithBot ℕ∞} (h : a + 1 < b) : a + 2 ≤ b := by
  cases a with
  | bot => simp
  | coe a =>
    by_cases inf : a = ⊤
    · subst a
      simp at h
    · cases b with
      | bot => simp at h
      | coe b =>
        rw [← WithBot.coe_one,← WithBot.coe_add,WithBot.coe_lt_coe] at h
        rw [← WithBot.coe_ofNat,← WithBot.coe_add,WithBot.coe_le_coe]
        rw [← one_add_one_eq_two,← add_assoc]
        exact (ENat.add_one_le_iff (by simp [inf])).mpr h

variable {k : Type} [Field k] {W : Scheme.{0}} (g : W ⟶ Spec (.of k)) [IsProper g]
  (hf : IsProjectiveMorphism g) (A : W.Modules) [IsInvertibleModule W A] (amp : IsAmple W A)
  (m : ℕ) (L : powSections A 1) (G : powSections A m) (H : Γ(natTensorPow A (1+m), ⊤))
  (z : AlgebraicClosure k) (prec : ℕ) [NeZero prec]
local notation "π" => intrinsicTotalProjection g A m L G H
local notation "Tz" => trait (k := k) z
local notation "XT" => pullback (π) (Tz)
local notation "Z" => geometricPencilFibre g A m L G H z
local notation "iT" => traitSpecialMember (π) z
local notation "jT" => pullback.snd (traitGenericParameter (Ω := AlgebraicClosure k)).hom (pullback.snd (π) (Tz))
local notation "M" => ModuleCat.{0} (ZMod prec)
local notation "C" => (constantSheaf (XT).smallEtaleTopology M).obj (ModuleCat.of (ZMod prec) (ZMod prec))

local instance traitPencilProjectionProper : IsProper (π) := intrinsicTotalProjection_proper g A m L G H

variable
    (geom : IsIntegral (pullback g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) : Scheme) ∨
      (IsCohenMacaulay W ∧ ∀ D ∈ irreducibleComponents W, topologicalKrullDim D = topologicalKrullDim W))
    (pos : 0 < topologicalKrullDim W)
    (base : topologicalKrullDim ((nonvanishingLocus _ (globalSection W _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ : Set W) + 1 < topologicalKrullDim W)
    (prime : ringChar k = 0 ∨ prec.Coprime (ringChar k))

include base in
private theorem traitFixedSection_codimension :
    topologicalKrullDim ((intrinsicSectionIdeal (natTensorPow A (1+m)) H).comap
      (intrinsicSectionIdeal (natTensorPow A 1) (globalSection W _ L)).subschemeι).subscheme + 2 ≤ topologicalKrullDim W := by
  rw [doubleSection_dimension,sectionSupport,sectionSupport]
  exact dim_add_two_of_lt base

set_option maxHeartbeats 800000 in
include hf amp geom pos base prime in
/-- Under (H1) or (H1′) and (H2), regular points impose no separate
pointwise vanishing hypothesis. The remaining cohomological inputs are
smooth local acyclicity on the smooth open, the positive nearby support
estimate and the cohomological dimension estimate for its supports. -/
theorem geometricPencilTrait_specialization_range
    (n d : ℕ) (hd : d ≤ n)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (nearbyBound : ∀ q : ℕ, 0 < q → supportDimLE ((nearby (jT) (iT) (C)).homology q) ((n : ℤ)-q))
    (cd : ∀ (q : ℤ) (r p : ℕ), supportDimLE ((vanishing (jT) (iT) (C)).homology q) r → 2*r < p →
      Subsingleton (Abelian.Ext.{1} ((constantSheaf (Z).smallEtaleTopology M).obj (ModuleCat.of (ZMod prec) (ZMod prec)))
        ((vanishing (jT) (iT) (C)).homology q) p)) :
    Function.Surjective (globalSpecialization (jT) (iT) (C) ((n : ℤ)+d+1)) ∧
      ∀ b : ℤ, (n : ℤ)+d+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (C) b) := by
  have : IsProper (π) := intrinsicTotalProjection_proper g A m L G H
  have : Flat (π) := intrinsicTotalProjection_flat g hf A amp m L G H geom pos base
  apply geometricPencilFibre_specialization_of_support g A m L G H amp (geom.imp_right And.right) _ z (jT) (iT)
    (C) n d hd bound nearbyBound _ cd
  · exact traitFixedSection_codimension A m L H base
  · intro q _ x hx
    exact geometricTrait_regular_vanishing (π) z prec acyclic (by rwa [← Algebra.ringChar_eq k (AlgebraicClosure k)]) x hx q

local instance traitSheafHasExt (V : Scheme.{0}) : HasExt.{1} (Sheaf V.smallEtaleTopology AddCommGrpCat.{1}) := by
  let := Sheaf.locallySmall_of_small.{1,1,0,1,2} V.smallEtaleTopology AddCommGrpCat.{1}
  let := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} V.smallEtaleTopology AddCommGrpCat.{1}
  exact hasExt_of_enoughInjectives.{1} _

local notation "η" => traitGenericParameter (Ω := AlgebraicClosure k)
local notation "Uη" => pullback (η).hom (pullback.snd (π) (Tz))

set_option maxHeartbeats 800000 in
include hf amp geom pos base prime in
/-- For a geometrically regular fixed section, the isolated-singularity
case only uses the affine-space bound of Stacks 0F0V and the smooth-open
case of 0GJQ. Both apply over the specified completed trait. -/
theorem geometricPencilTrait_isolated_specialization
    (fixed : singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))) = ∅)
    (n : ℕ) (dim : topologicalKrullDim (Uη : Scheme.{0}) ≤ n)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (spaces : ∀ a : ℕ, 0 < a → a ≤ n →
      Scheme.etaleCohomologicalDimension.{0} (Spec (CommRingCat.of (MvPolynomial (Fin a) (η).residueField))) ≤ a) :
    Function.Surjective (globalSpecialization (jT) (iT) (C) ((n : ℤ)+1)) ∧
      ∀ b : ℤ, (n : ℤ)+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (C) b) := by
  have : Flat (π) := intrinsicTotalProjection_flat g hf A amp m L G H geom pos base
  apply geometricPencilFibre_specialization_of_regular_fixedSection g A m L G H amp (geom.imp_right And.right)
    (traitFixedSection_codimension A m L H base) z (jT) (iT) (C) fixed n
  · intro q hq
    have : IsAffineHom (jT) := MorphismProperty.pullback_snd _ _ (isAffineHom_of_isAffine (η).hom)
    exact nearby_zero_of_affineSpace_bound (jT) (iT) (pullback.fst (η).hom (pullback.snd (π) (Tz))) (C)
      prec (NeZero.pos _) (ZMod.natCast_self _) n q dim hq spaces
  · intro q _ x hx
    exact geometricTrait_regular_vanishing (π) z prec acyclic (by rwa [← Algebra.ringChar_eq k (AlgebraicClosure k)]) x hx q

open EtaleSpecialization
variable (ℓ : ℕ) [Fact ℓ.Prime] (a : ℕ)
local notation "Aℓ" => ℤ_[ℓ]
local notation "Nℓ" => (coefficientTower ℓ).obj (Opposite.op a)
local notation "Cℓ" => (constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} Aℓ)).obj (Nℓ)

set_option maxHeartbeats 800000 in
include hf amp geom pos base in
/-- The isolated-singularity specialization range on every level of the original
ℤℓ-coefficient tower, over a single scalar ring at all precisions. -/
theorem geometricPencilTrait_isolated_adic_specialization
    (invertible : ringChar k = 0 ∨ ℓ.Coprime (ringChar k))
    (fixed : singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))) = ∅)
    (n : ℕ) (dim : topologicalKrullDim (Uη : Scheme.{0}) ≤ n)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (spaces : ∀ a : ℕ, 0 < a → a ≤ n →
      Scheme.etaleCohomologicalDimension.{0} (Spec (CommRingCat.of (MvPolynomial (Fin a) (η).residueField))) ≤ a) :
    Function.Surjective (globalSpecialization (jT) (iT) (Cℓ) ((n : ℤ)+1)) ∧
      ∀ b : ℤ, (n : ℤ)+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (Cℓ) b) := by
  have : Flat (π) := intrinsicTotalProjection_flat g hf A amp m L G H geom pos base
  apply geometricPencilFibre_specialization_of_regular_fixedSection g A m L G H amp (geom.imp_right And.right)
    (traitFixedSection_codimension A m L H base) z (jT) (iT) (Cℓ) fixed n
  · intro q hq
    have : IsAffineHom (jT) := MorphismProperty.pullback_snd _ _ (isAffineHom_of_isAffine (η).hom)
    let S := constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} Aℓ)
    let last : IsTerminal (baseObject (XT)) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ h ↦ eq_toBase h)
    have : S.Additive := (constantSheafAdj _ _ last).left_adjoint_additive
    exact nearby_zero_of_annihilator (jT) (iT) (pullback.fst (η).hom (pullback.snd (π) (Tz))) (Cℓ)
      (ℓ^(a+1)) (pow_pos (Fact.out : ℓ.Prime).pos _) (coefficientAnnihilator_map S (coefficientTower_annihilator ℓ a)) n q dim hq spaces
  · intro q _ x hx
    exact geometricTrait_regular_vanishing_adic (π) z ℓ acyclic (by rwa [← Algebra.ringChar_eq k (AlgebraicClosure k)]) a x hx q

set_option maxHeartbeats 800000 in
include hf amp geom pos base in
/-- Specialization follows from the cohomological dimension bound for the actual
annihilated module sheaves supported on the closed member. -/
theorem geometricPencilTrait_adic_specialization_of_supportedExt
    (invertible : ringChar k = 0 ∨ ℓ.Coprime (ringChar k)) (n d : ℕ) (hd : d ≤ n)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (nearbyBound : ∀ q : ℕ, 0 < q → supportDimLE ((nearby (jT) (iT) (Cℓ)).homology q) ((n:ℤ)-q))
    (cd : ∀ (G' : Sheaf (Z).smallEtaleTopology (ModuleCat.{0} Aℓ)) (r p : ℕ), r ≤ d →
      ℓ^(a+1) • 𝟙 G' = 0 → supportDimLE G' r → 2*r < p →
      Subsingleton (Abelian.Ext.{1} ((constantSheaf (Z).smallEtaleTopology (ModuleCat.{0} Aℓ)).obj
        (ModuleCat.of Aℓ Aℓ)) G' p)) :
    Function.Surjective (globalSpecialization (jT) (iT) (Cℓ) ((n:ℤ)+d+1)) ∧
      ∀ b : ℤ, (n:ℤ)+d+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (Cℓ) b) := by
  have : Flat (π) := intrinsicTotalProjection_flat g hf A amp m L G H geom pos base
  have cut := traitFixedSection_codimension A m L H base
  let V (q : ℤ) := (vanishing (jT) (iT) (Cℓ)).homology q
  have regular (q : ℤ) (x : (Z)) (hx : x ∈ regularLocus (Z)) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (V q)) :=
    geometricTrait_regular_vanishing_adic (π) z ℓ acyclic
      (by rwa [← Algebra.ringChar_eq k (AlgebraicClosure k)]) a x hx q
  apply geometricPencilFibre_specialization_of_support g A m L G H amp (geom.imp_right And.right) cut z (jT) (iT)
    (Cℓ) n d hd bound nearbyBound (fun q _ ↦ regular q)
  intro q r p supp high
  let S := constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} Aℓ)
  let last : IsTerminal (baseObject (XT)) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ w ↦ eq_toBase w)
  have : S.Additive := (constantSheafAdj _ _ last).left_adjoint_additive
  have killed := vanishingCohomology_annihilator (jT) (iT) (Cℓ) (ℓ^(a+1))
    (coefficientAnnihilator_map S (coefficientTower_annihilator ℓ a)) q
  have support : supportDimLE (V q) (min r d : ℕ) := by
    rcases le_total r d with hrd | hdr
    · simpa [min_eq_left hrd] using supp
    · rw [min_eq_right hdr]
      exact geometricPencilFibre_supportDimLE g A m L G H amp (geom.imp_right And.right) cut z (V q) d bound (regular q)
  exact cd (V q) (min r d) p (min_le_right r d) killed support
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (min_le_left r d)) high)

set_option maxHeartbeats 800000 in
include hf amp geom pos base in
/-- SGA 7 I, 4.3 for all finite ℓ-adic levels with arbitrary singular-locus
bound d. Cohomological dimension is needed only on separated schemes of
dimension at most d over the closed geometric parameter field. -/
theorem geometricPencilTrait_adic_specialization_of_separatedBound
    (invertible : ringChar k = 0 ∨ ℓ.Coprime (ringChar k)) (n d : ℕ) (hd : d ≤ n)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (nearbyBound : ∀ q : ℕ, 0 < q → supportDimLE ((nearby (jT) (iT) (Cℓ)).homology q) ((n:ℤ)-q))
    (spaces : ∀ r : ℕ, r ≤ d → ∀ (V : Scheme.{0}) (h : V ⟶ Spec (.of (AlgebraicClosure k)))
      [LocallyOfFiniteType h] [IsSeparated h] [CompactSpace V], topologicalKrullDim V ≤ r →
      Scheme.IsEtaleCohomologyBound V ((2*r : ℕ) : ℕ∞)) :
    Function.Surjective (globalSpecialization (jT) (iT) (Cℓ) ((n:ℤ)+d+1)) ∧
      ∀ b : ℤ, (n:ℤ)+d+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (Cℓ) b) := by
  apply geometricPencilTrait_adic_specialization_of_supportedExt g hf A amp m L G H z geom pos base ℓ a invertible n d hd bound acyclic nearbyBound
  intro G' r p hr killed support high
  let h := pullback.snd (π) (pencilFieldParameter (k := k) z)
  have : CompactSpace (Z) := QuasiCompact.compactSpace_of_compactSpace h
  exact supportedModuleExt_vanish_of_separatedBound h G' _ (pow_pos (Fact.out : ℓ.Prime).pos _) killed
    r p support high (spaces r hr)

include hf amp geom pos base in
/-- In the range d ≤ 1 of the pencil application, the support dimension
input in SGA 7 I, 4.3 reduces to Stacks 0A5B for constant prime
coefficients on smooth curves. All finite levels use the same base case. -/
theorem geometricPencilTrait_adic_specialization_of_smoothCurves
    (invertible : ringChar k = 0 ∨ ℓ.Coprime (ringChar k)) (n d : ℕ) (hd : d ≤ n) (small : d ≤ 1)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (nearbyBound : ∀ q : ℕ, 0 < q → supportDimLE ((nearby (jT) (iT) (Cℓ)).homology q) ((n:ℤ)-q))
    (curves : ∀ p : ℕ, p.Prime → Stacks.EtaleCohomology.CurveStatementsConstantOnSmoothCurves
      (AlgebraicClosure k) (AddCommGrpCat.of (ULift.{1} (ZMod p)))) :
    Function.Surjective (globalSpecialization (jT) (iT) (Cℓ) ((n:ℤ)+d+1)) ∧
      ∀ b : ℤ, (n:ℤ)+d+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (Cℓ) b) := by
  apply geometricPencilTrait_adic_specialization_of_separatedBound g hf A amp m L G H z geom pos base ℓ a
    invertible n d hd bound acyclic nearbyBound
  intro r hr V h _ _ _ dim
  exact finiteTypeCurve_bound_of_smoothPrime h curves r (hr.trans small) dim


local notation "binaryC" => (constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} ℤ_[2])).obj
  ((coefficientTower 2).obj (Opposite.op a))

include hf amp geom pos base in
/-- At every level of the binary tower and for d ≤ 1, the punctured
nearby-cycle support estimate and local acyclicity on the smooth open
suffice for the specialization range. The support cohomology input
follows from the binary-power étale bound on curves. -/
theorem geometricPencilTrait_binary_specialization
    (invertible : ringChar k = 0 ∨ Nat.Coprime 2 (ringChar k)) (n d : ℕ) (hd : d ≤ n) (small : d ≤ 1)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (nearbyBound : ∀ q : ℕ, 0 < q → supportDimLE ((nearby (jT) (iT) (binaryC)).homology q) ((n:ℤ)-q)) :
    Function.Surjective (globalSpecialization (jT) (iT) (binaryC) ((n:ℤ)+d+1)) ∧
      ∀ b : ℤ, (n:ℤ)+d+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (binaryC) b) := by
  apply geometricPencilTrait_adic_specialization_of_supportedExt g hf A amp m L G H z geom pos base 2 a invertible n d hd bound acyclic nearbyBound
  intro G' r p hr killed support high
  let h := pullback.snd (π) (pencilFieldParameter (k := k) z)
  have : CompactSpace (Z) := QuasiCompact.compactSpace_of_compactSpace h
  have : NeZero (2 : AlgebraicClosure k) := ⟨Ring.two_ne_zero (by
    rw [← Algebra.ringChar_eq k (AlgebraicClosure k)]
    intro eq
    rcases invertible with h | h <;> simp [eq] at h)⟩
  exact supportedModuleExt_vanish_of_binaryCurve h G' (a+1) r p killed (hr.trans small) support high

include hf amp geom pos base in
/-- For the binary pencil with singular support of dimension at most one,
SGA 7 I, 4.2(ii) is needed only in degree n, for one-dimensional support.
Binary affine vanishing supplies 4.2(i) in every degree above n. -/
theorem geometricPencilTrait_binary_specialization_of_criticalSupport
    (invertible : ringChar k = 0 ∨ Nat.Coprime 2 (ringChar k)) (n d : ℕ) (hd : d ≤ n) (small : d ≤ 1)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (dim : topologicalKrullDim (Uη : Scheme.{0}) ≤ n)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (topSupport : d = 1 → 0 < n → supportDimLE ((nearby (jT) (iT) (binaryC)).homology (n : ℤ)) 0) :
    Function.Surjective (globalSpecialization (jT) (iT) (binaryC) ((n:ℤ)+d+1)) ∧
      ∀ b : ℤ, (n:ℤ)+d+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (binaryC) b) := by
  apply geometricPencilTrait_binary_specialization g hf A amp m L G H z geom pos base a invertible n d hd small bound acyclic
  have : Flat (π) := intrinsicTotalProjection_flat g hf A amp m L G H geom pos base
  apply geometricPencilFibre_nearbySupport_of_criticalDegrees g A m L G H amp (geom.imp_right And.right)
    (traitFixedSection_codimension A m L H base) z (jT) (iT) (binaryC) n d bound
  · intro q _ x hx
    exact geometricTrait_regular_vanishing_adic (π) z 2 acyclic
      (by rwa [← Algebra.ringChar_eq k (AlgebraicClosure k)]) a x hx q
  · intro q hq
    have : IsAffineHom (jT) := MorphismProperty.pullback_snd _ _ (isAffineHom_of_isAffine (η).hom)
    let S := constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} ℤ_[2])
    let last : IsTerminal (baseObject (XT)) := IsTerminal.ofUniqueHom (fun _ ↦ toBase _) (fun _ w ↦ eq_toBase w)
    have : S.Additive := (constantSheafAdj _ _ last).left_adjoint_additive
    let Ω := AlgebraicClosure k
    have hΩ : NeZero (2 : Ω) := ⟨Ring.two_ne_zero (by
      rw [← Algebra.ringChar_eq k Ω]
      intro eq
      rcases invertible with h | h <;> simp [eq] at h)⟩
    let K := FractionRing (PowerSeries Ω)
    let φ := ((algebraMap K (AlgebraicClosure K)).comp (algebraMap (PowerSeries Ω) K)).comp (PowerSeries.C (R := Ω))
    have : NeZero (2 : (η).residueField) :=
      ⟨by change (2 : AlgebraicClosure K) ≠ 0; simpa only [map_ofNat] using (map_ne_zero φ).mpr hΩ.out⟩
    exact nearby_binaryPower_zero (jT) (iT) (pullback.fst (η).hom (pullback.snd (π) (Tz))) (binaryC)
      (a+1) (coefficientAnnihilator_map S (coefficientTower_annihilator 2 a)) n dim q hq
  · intro q hq hqd hqn
    obtain rfl : q = n := by omega
    simpa using topSupport (by omega) hq

set_option linter.unusedVariables false in
include hf amp geom pos base in
/-- The formulation with an explicit affine-space dimension bound. -/
theorem geometricPencilTrait_binary_specialization_of_topSupport
    (invertible : ringChar k = 0 ∨ Nat.Coprime 2 (ringChar k)) (n d : ℕ) (hd : d ≤ n) (small : d ≤ 1)
    (bound : max 0 (topologicalKrullDim (singularLocus (pencilFixedSectionAfter A m L H
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))))) + 1) ≤ d)
    (dim : topologicalKrullDim (Uη : Scheme.{0}) ≤ n)
    (acyclic : IsUniversallyLocallyAcyclic ((π).smoothLocus.ι ≫ (π)))
    (spaces : ∀ b : ℕ, 0 < b → b ≤ n →
      Scheme.etaleCohomologicalDimension.{0} (Spec (.of (MvPolynomial (Fin b) (η).residueField))) ≤ b)
    (topSupport : d = 1 → 0 < n → supportDimLE ((nearby (jT) (iT) (binaryC)).homology (n : ℤ)) 0) :
    Function.Surjective (globalSpecialization (jT) (iT) (binaryC) ((n:ℤ)+d+1)) ∧
      ∀ b : ℤ, (n:ℤ)+d+1 < b → Function.Bijective (globalSpecialization (jT) (iT) (binaryC) b) := by
  clear spaces
  exact geometricPencilTrait_binary_specialization_of_criticalSupport g hf A amp m L G H z geom pos base a
    invertible n d hd small bound dim acyclic topSupport

end DimensionGrowth.Katz
