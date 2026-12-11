/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedHomDevissage
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleLevelComparison

/-! Ordinary sheaf Ext finiteness implies finiteness of bounded
constructible Hom sets and compatibility of independent Fourier comparisons. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))

/-- Finite Ext between pairs of constructible sheaves in every degree
on the given affine space. -/
@[expose] def HasFiniteConstructibleExt (A : Type) [CommRing A] : Prop :=
  ∀ (F G : EtaleModules.{0,0} A (V)), IsConstructibleEtaleModule A F →
    IsConstructibleEtaleModule A G → ∀ q : ℕ, Finite (Abelian.Ext.{1} F G q)

/-- For the actual category of bounded constructible complexes on affine
space, no higher finiteness input beyond Ext of ordinary sheaves is needed. -/
theorem finiteHom_boundedConstructible_of_sheafExt (A : Type) [CommRing A]
    (ext : HasFiniteConstructibleExt k m A) (X Y : (vectorBoundedConstructible k m A).FullSubcategory) :
    Finite (X ⟶ Y) := by
  obtain ⟨⟨⟨a,lx⟩,⟨b,ux⟩⟩,cx⟩ := X.property
  obtain ⟨⟨⟨c,ly⟩,⟨d,uy⟩⟩,cy⟩ := Y.property
  have fin : Finite (X.obj ⟶ Y.obj) := finiteHom_of_boundedCohomologyExt X.obj Y.obj a c
    (b-a).toNat (d-c).toNat ((DerivedCategory.Plus.isGE_iff ..).mpr lx)
    ((DerivedCategory.Plus.isLE_iff ..).mpr (fun i h ↦ ux i (by omega)))
    ((DerivedCategory.Plus.isGE_iff ..).mpr ly)
    ((DerivedCategory.Plus.isLE_iff ..).mpr (fun i h ↦ uy i (by omega)))
    (fun i _ _ j _ _ ↦ ext _ _ (cx i) (cy j))
  have : Finite ((vectorBoundedConstructible k m A).ι.obj X ⟶ (vectorBoundedConstructible k m A).ι.obj Y) := fin
  exact Finite.of_injective (vectorBoundedConstructible k m A).ι.map (vectorBoundedConstructible k m A).ι.map_injective

variable [Fintype k] (B : BigEtaleSite.{0}) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (j : CompactificationOf (Over.mk (fourierVectorBase k m))) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "P" => boundedUniversalOrderSystems k m ι ψ
local notation "R" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "Q" => (binaryDenominators (P).FullSubcategory).Q
local notation "T" n:arg => boundedConstructibleVectorTransform k m (R n) (originalOrderCharacter ι ψ n) B (fourierOriginLift k) j
local notation "S" => sharedRationalOrderEquivalence m ι ψ nt

/-- For arbitrary bounded universal lattices, ordinary sheaf Ext
finiteness at every precision lets independent Fourier isomorphisms
descend to one comparison over the shared rational coefficients. -/
theorem nonempty_commonOrderFourierIso_of_sheafExt (X Y : (P).FullSubcategory)
    (ext : ∀ n : ℕ, HasFiniteConstructibleExt k m (R n))
    (compare : ∀ n : ℕ, Nonempty (Y.obj.level n ≅ (T n).obj (X.obj.level n))) :
    Nonempty ((S).functor.obj ((Q).obj Y) ≅
      (commonOrderFourierEquivalence k m ι B j ψ odd nt).functor.obj ((S).functor.obj ((Q).obj X))) := by
  apply nonempty_commonOrderFourierIso_of_finiteLevels k m B ι ψ j odd nt X Y _ compare
  intro n
  have := finiteHom_boundedConstructible_of_sheafExt k m (R n) (ext n) (Y.obj.level n) ((T n).obj (X.obj.level n))
  exact Finite.of_injective Iso.hom (fun _ _ h ↦ Iso.ext h)

end DimensionGrowth.Fourier
