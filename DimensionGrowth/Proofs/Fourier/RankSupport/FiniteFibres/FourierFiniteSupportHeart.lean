/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorEquivalence
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorUpperReflection
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Simple

/-! On finite coefficients the normalized equivalence preserves the upper
support condition, its right orthogonal, and simple objects of their middle
intersection. The construction uses the actual bounded constructible category. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "π" => fourierVectorBase k m
local notation "P" => vectorBoundedConstructible k m Λ
local notation "C" => (P).FullSubcategory
local notation "H" n => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (V)) n

/-- Perverse upper support at all geometric points in degree t. -/
@[expose] def vectorUpperCondition (t : ℤ) : ObjectProperty (C) :=
  fun K ↦ etaleUpperSupport k Λ (π) K.obj t

instance (t : ℤ) : (vectorUpperCondition k m Λ t).IsClosedUnderIsomorphisms where
  of_iso e h i s n hn gt :=
    (h i s n hn gt).of_iso ((((H i) ⋙ etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb s.hom).mapIso
      ((P).ι.mapIso e)).symm)

local notation "U" t => vectorUpperCondition k m Λ t

/-- The middle support and orthogonality conditions on the finite category. -/
abbrev finiteMiddleSupport : ObjectProperty (C) := (U 0) ⊓ (U (-1)).rightOrthogonal

private theorem rightOrthogonal_iff_of_equivalence {D : Type*} [Category* D] [HasZeroMorphisms D]
    (F : D ⥤ D) [F.IsEquivalence] (U₀ : ObjectProperty D) [U₀.IsClosedUnderIsomorphisms]
    (upper : ∀ X, U₀ (F.obj X) ↔ U₀ X) (Y : D) :
    U₀.rightOrthogonal (F.obj Y) ↔ U₀.rightOrthogonal Y := by
  have := Functor.preservesZeroMorphisms_of_full F
  constructor
  · intro h X f hX
    apply F.map_injective
    rw [Functor.map_zero]
    exact h (F.map f) ((upper X).mpr hX)
  · intro h X f hX
    let e := F.objObjPreimageIso X
    have hT := (upper (F.objPreimage X)).mp (U₀.prop_of_iso e.symm hX)
    have hz := h (F.preimage (e.hom ≫ f)) hT
    apply (cancel_epi e.hom).mp
    rw [comp_zero,← F.map_preimage (e.hom ≫ f),hz,Functor.map_zero]

variable [Fintype k] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m))) (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ x : k, ψ x = 0) (unit : IsUnit (Fintype.card k : Λ))
local notation "F" => boundedConstructibleVectorTransform k m Λ ψ B o j

include jl sum unit in
theorem vectorUpperCondition_transform_iff (K : (C)) (t : ℤ) :
    (U t) ((F).obj K) ↔ (U t) K := by
  obtain ⟨⟨⟨a,l⟩,⟨b,h⟩⟩,co⟩ := K.property
  let n := (b-a).toNat
  exact normalizedVector_upperSupport_iff Λ k m ψ B o j jl sum unit K.obj a t n
    ((DerivedCategory.Plus.isGE_iff ..).mpr l)
    ((DerivedCategory.Plus.isLE_iff ..).mpr fun q hq ↦ h q (by dsimp [n] at hq; omega))
    (fun q _ _ ↦ co q)

include jl sum unit in
/-- Fourier preserves and reflects all right orthogonals of perverse upper bounds. -/
theorem vectorLowerOrthogonal_transform_iff (K : (C)) (t : ℤ) :
    (U (t-1)).rightOrthogonal ((F).obj K) ↔ (U (t-1)).rightOrthogonal K := by
  have := boundedConstructibleVectorTransform_isEquivalence k m Λ ψ B o j jl sum unit
  exact rightOrthogonal_iff_of_equivalence (F) (U (t-1)) (fun X ↦
    vectorUpperCondition_transform_iff k m Λ ψ B o j jl sum unit X (t-1)) K

include jl sum unit in
/-- The normalized transform restricts to an equivalence of the full
subcategory cut out by the middle support and orthogonality conditions. -/
def finiteMiddleSupportEquivalence :
    (finiteMiddleSupport k m Λ).FullSubcategory ≌ (finiteMiddleSupport k m Λ).FullSubcategory := by
  have := boundedConstructibleVectorTransform_isEquivalence k m Λ ψ B o j jl sum unit
  apply (F).asEquivalence.congrFullSubcategory
  funext X
  exact propext (and_congr (vectorUpperCondition_transform_iff k m Λ ψ B o j jl sum unit X 0)
    (vectorLowerOrthogonal_transform_iff k m Λ ψ B o j jl sum unit X 0))

/-- Simplicity inside this finite-coefficient subcategory is preserved and reflected. -/
theorem finiteMiddleSupport_simple_iff (X : (finiteMiddleSupport k m Λ).FullSubcategory) :
    Simple ((finiteMiddleSupportEquivalence k m Λ ψ B o j jl sum unit).functor.obj X) ↔ Simple X :=
  simple_obj_iff _ X

/-- At every positive precision of the original order, the normalized
Fourier transform is an equivalence on bounded constructible complexes. -/
theorem originalOrderVectorTransform_isEquivalence (ι : Coeff →+* ℂ) (χ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : χ ≠ 1) (a : ℕ) :
    (boundedConstructibleVectorTransform k m _ (originalOrderCharacter ι χ a) B (fourierOriginLift k) j).IsEquivalence := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  let c := Katz.finiteCharacterResidue ι χ
  exact boundedConstructibleVectorTransform_isEquivalence k m _ _ B (fourierOriginLift k) j
    IsCofiltered.nonempty.some (originalOrderCharacter_sum c odd nt a) (originalOrder_cardUnit c odd a)

end DimensionGrowth.Fourier
