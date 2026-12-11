/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalOrderSystems
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderSystemSupport

/-! Perverse upper support via a lattice and its intrinsic right orthogonal in
the ambient rational category. The orthogonality test ranges over rational maps. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (m : ℕ) (B : BigEtaleSite.{0})
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "P" => boundedUniversalOrderSystems k m ι ψ
local notation "M" => originalOrderMiddleSystems k m ι ψ
local notation "A" n:arg => characterOrderLevel ι ψ (n+1)
local notation "C" => rationalBoundedOrderSystems k m ι ψ
local notation "T" => originalOrderBoundedUniversalEquivalence k m B ι ψ j odd nt
local notation "E" => originalOrderRationalEquivalence k m B ι ψ j odd nt
local notation "Q" => (binaryDenominators (P).FullSubcategory).Q

/-- An upper lattice has the indicated geometric upper support bound in every precision. -/
abbrev originalOrderUpperLevels (t : ℤ) : ObjectProperty (P).FullSubcategory :=
  fun X ↦ ∀ n, vectorUpperCondition k m (A n) t (X.obj.level n)

/-- The upper bound in the rational category is witnessed by a single compatible lattice. -/
abbrev rationalOrderUpper (t : ℤ) : ObjectProperty (C) :=
  ((originalOrderUpperLevels k m ι ψ t).ι ⋙ (Q)).essImage

local notation "U" t:arg => rationalOrderUpper k m ι ψ t

include odd nt in
theorem originalOrderUpperLevels_transform_iff (X : (P).FullSubcategory) (t : ℤ) :
    originalOrderUpperLevels k m ι ψ t ((T).functor.obj X) ↔ originalOrderUpperLevels k m ι ψ t X := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  let c := Katz.finiteCharacterResidue ι ψ
  apply forall_congr'
  intro n
  exact vectorUpperCondition_transform_iff k m _ _ B (fourierOriginLift k) j IsCofiltered.nonempty.some
    (originalOrderCharacter_sum c odd nt n) (originalOrder_cardUnit c odd n) (X.obj.level n) t

/-- The rational equivalence preserves and reflects each upper support bound witnessed by a lattice. -/
theorem rationalOrderUpper_transform_iff (Y : (C)) (t : ℤ) : (U t) ((E).functor.obj Y) ↔ (U t) Y := by
  let c := binaryLocalizedEquivalenceComparison (T).functor
  let b := originalOrderUpperLevels_transform_iff k m B ι ψ j odd nt
  have iso {X Y : (P).FullSubcategory} (e : X ≅ Y) (h : originalOrderUpperLevels k m ι ψ t X) :
      originalOrderUpperLevels k m ι ψ t Y := fun n ↦
    (vectorUpperCondition k m (A n) t).prop_of_iso
      ((CoefficientSystem.evaluation n).mapIso ((P).ι.mapIso e)) (h n)
  constructor
  · rintro ⟨Z,⟨e⟩⟩
    let X := (T).functor.objPreimage Z.obj
    let u := (T).functor.objObjPreimageIso Z.obj
    exact ⟨⟨X,(b X t).mp (iso u.symm Z.property)⟩,
      ⟨(E).functor.preimageIso (c.app X ≪≫ (Q).mapIso u ≪≫ e)⟩⟩
  · rintro ⟨X,⟨e⟩⟩
    exact ⟨⟨(T).functor.obj X.obj,(b X.obj t).mpr X.property⟩,
      ⟨(c.app X.obj).symm ≪≫ (E).functor.mapIso e⟩⟩

/-- Orthogonality is tested on all morphisms after inverting 2. -/
theorem rationalOrderLower_transform_iff (Y : (C)) (t : ℤ) :
    (U (t-1)).rightOrthogonal ((E).functor.obj Y) ↔ (U (t-1)).rightOrthogonal Y := by
  let F := (E).functor
  let u := fun X ↦ rationalOrderUpper_transform_iff k m B ι ψ j odd nt X (t-1)
  have := Functor.preservesZeroMorphisms_of_full F
  constructor
  · intro h X f hX
    apply F.map_injective
    rw [Functor.map_zero]
    exact h (F.map f) ((u X).mpr hX)
  · intro h X f hX
    let e := F.objObjPreimageIso X
    have hT := (u (F.objPreimage X)).mp ((U (t-1)).prop_of_iso e.symm hX)
    have hz := h (F.preimage (e.hom ≫ f)) hT
    apply (cancel_epi e.hom).mp
    rw [comp_zero,← F.map_preimage (e.hom ≫ f),hz,Functor.map_zero]

/-- An integral middle lattice gives rational orthogonality against every upper
lattice of degree minus one, including maps with denominators. -/
theorem rationalMiddleOrderObjects_lower {Y : (C)} (hY : rationalMiddleOrderObjects k m ι ψ Y) :
    (U (-1)).rightOrthogonal Y := by
  obtain ⟨Z,⟨eZ⟩⟩ := hY
  intro X f hX
  obtain ⟨X₀,⟨eA⟩⟩ := hX
  let g := eA.hom ≫ f ≫ eZ.inv
  obtain ⟨n,a,ha⟩ := binaryLocalization_clear (P).FullSubcategory g
  have az : a = 0 := by
    apply (P).ι.map_injective
    apply CoefficientSystem.Hom.ext
    funext i
    exact (Z.property.2 i).2 (a.hom.app i) (X₀.property i)
  have gz : g = 0 := (binaryLocalization_smul_bijective (P).FullSubcategory _ _ n).injective
    (by simpa [az] using ha)
  apply (cancel_epi eA.hom).mp
  apply (cancel_mono eZ.inv).mp
  simpa [g, Category.assoc] using gz

/-- Both ambient support conditions hold for every rationalized integral middle lattice. -/
theorem rationalMiddleOrderObjects_support {Y : (C)} (hY : rationalMiddleOrderObjects k m ι ψ Y) :
    (U 0) Y ∧ (U (-1)).rightOrthogonal Y := by
  refine ⟨?_,rationalMiddleOrderObjects_lower k m ι ψ hY⟩
  obtain ⟨Z,⟨e⟩⟩ := hY
  exact ⟨⟨(middleOrderSystemInclusion k m ι ψ).obj Z,fun n ↦ (Z.property.2 n).1⟩,⟨e⟩⟩

/-- The middle conditions defined using all rational morphisms in the ambient category. -/
abbrev rationalOrderSupportMiddle : ObjectProperty (C) := (U 0) ⊓ (U (-1)).rightOrthogonal

/-- The rational Fourier transform restricts to the subcategory defined by the
upper bound and its intrinsic orthogonal, independently of any middle lattice. -/
@[expose] def rationalOrderSupportEquivalence :
    (rationalOrderSupportMiddle k m ι ψ).FullSubcategory ≌ (rationalOrderSupportMiddle k m ι ψ).FullSubcategory := by
  apply (E).congrFullSubcategory
  funext X
  exact propext (and_congr (rationalOrderUpper_transform_iff k m B ι ψ j odd nt X 0)
    (rationalOrderLower_transform_iff k m B ι ψ j odd nt X 0))

/-- Simplicity in the full rational middle subcategory is preserved and reflected. -/
theorem rationalOrderSupport_simple_iff (X : (rationalOrderSupportMiddle k m ι ψ).FullSubcategory) :
    Simple ((rationalOrderSupportEquivalence k m B ι ψ j odd nt).functor.obj X) ↔ Simple X :=
  simple_obj_iff _ X

/-- On shared complexes realized over the character order, the comparison only
uses membership and simplicity in this concrete subcategory and the normalization
of the geometric transform. -/
theorem rationalOrderSupport_preservesPerverse (H : EtaleData) (realize : H.complex k m → (C))
    (middle : ∀ L, H.perverse L ↔ rationalOrderSupportMiddle k m ι ψ (realize L))
    (simple : ∀ L, H.simplePerverse L ↔ ∃ h : rationalOrderSupportMiddle k m ι ψ (realize L),
      Simple (⟨realize L,h⟩ : (rationalOrderSupportMiddle k m ι ψ).FullSubcategory))
    (comparison : ∀ L, realize (H.fourier ψ L) ≅ (E).functor.obj (realize L)) (L : H.complex k m) :
    (H.perverse L → H.perverse (H.fourier ψ L)) ∧
      (H.simplePerverse L → H.simplePerverse (H.fourier ψ L)) := by
  let P₀ := rationalOrderSupportMiddle k m ι ψ
  let T₀ := rationalOrderSupportEquivalence k m B ι ψ j odd nt
  have image (h : P₀ (realize L)) : P₀ (realize (H.fourier ψ L)) :=
    P₀.prop_of_iso (comparison L).symm (T₀.functor.obj ⟨_,h⟩).property
  refine ⟨(middle _).mpr ∘ image ∘ (middle _).mp,?_⟩
  intro h
  obtain ⟨hL,hs⟩ := (simple L).mp h
  have := simple_obj T₀.functor (⟨_,hL⟩ : P₀.FullSubcategory)
  exact (simple _).mpr ⟨image hL, Simple.of_iso (Y := T₀.functor.obj ⟨_,hL⟩) (P₀.isoMk (comparison L))⟩

end DimensionGrowth.Fourier
