/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorAmplitude

/-! The normalized Fourier integral as a conservative endofunctor of the
bounded constructible derived category on the original affine space. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "Sh" => EtaleModules.{0,0} Λ (V)

/-- The usual bounded constructible condition, on the bounded-below model
where the compactly supported transform is defined. -/
abbrev vectorBoundedConstructible : ObjectProperty (DerivedCategory.Plus (Sh)) :=
  fun X ↦ DerivedCategoryB.derivedCategoryBBounded (IsConstructibleEtaleModule Λ) X.obj

variable [Fintype k] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "P" => vectorBoundedConstructible k m Λ
local notation "F" => normalizedVectorTransform k m Λ ψ B o j

/-- Restriction of the normalized Fourier integral to the full subcategory
of bounded complexes with constructible cohomology sheaves. -/
@[expose] def boundedConstructibleVectorTransform : (P).FullSubcategory ⥤ (P).FullSubcategory :=
  (P).lift ((P).ι ⋙ (F)) fun X ↦ by
    obtain ⟨⟨⟨a,lo⟩,⟨b,hi⟩⟩,co⟩ := X.property
    obtain ⟨l,u⟩ := normalizedVector_amplitude k m ψ B o j X.obj a b
      ((DerivedCategory.Plus.isGE_iff ..).mpr lo) ((DerivedCategory.Plus.isLE_iff ..).mpr hi)
    exact ⟨⟨⟨a-m,(DerivedCategory.Plus.isGE_iff ..).mp l⟩,⟨b+m,(DerivedCategory.Plus.isLE_iff ..).mp u⟩⟩,
      normalizedVector_constructible k m ψ B o j X.obj co⟩

/-- If the finite character has zero sum and the field order is invertible
in the coefficient ring, the endofunctor on the bounded constructible category
reflects isomorphisms. -/
theorem boundedConstructibleVectorTransform_reflectsIsomorphisms
    (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ x : k, ψ x = 0) (unit : IsUnit (Fintype.card k : Λ)) :
    (boundedConstructibleVectorTransform k m Λ ψ B o j).ReflectsIsomorphisms := by
  constructor
  intro X Y f hf
  obtain ⟨⟨⟨x₀,lx⟩,⟨x₁,ux⟩⟩,cx⟩ := X.property
  obtain ⟨⟨⟨y₀,ly⟩,⟨y₁,uy⟩⟩,cy⟩ := Y.property
  let a := min x₀ y₀
  let n := (max x₁ y₁ - a).toNat
  have : X.obj.IsGE a := (DerivedCategory.Plus.isGE_iff ..).mpr fun q h ↦ lx q (by dsimp [a] at h; omega)
  have : Y.obj.IsGE a := (DerivedCategory.Plus.isGE_iff ..).mpr fun q h ↦ ly q (by dsimp [a] at h; omega)
  have : X.obj.IsLE (a+n) := (DerivedCategory.Plus.isLE_iff ..).mpr fun q h ↦ ux q (by dsimp [n] at h; omega)
  have : Y.obj.IsLE (a+n) := (DerivedCategory.Plus.isLE_iff ..).mpr fun q h ↦ uy q (by dsimp [n] at h; omega)
  have h : IsIso ((F).map f.hom) := (P).ι.map_isIso ((boundedConstructibleVectorTransform k m Λ ψ B o j).map f)
  have : IsIso ((P).ι.map f) := normalizedVector_reflectsIso k m ψ B o j jl sum unit f.hom a n cx cy h
  exact isIso_of_reflects_iso f (P).ι

end DimensionGrowth.Fourier
