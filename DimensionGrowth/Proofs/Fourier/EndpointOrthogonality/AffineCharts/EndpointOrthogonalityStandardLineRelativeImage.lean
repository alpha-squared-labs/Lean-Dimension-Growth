/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointCharacterPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenCartesianBaseChange
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
public import TauCeti.AlgebraicGeometry.Compactification.BaseChange

/-! The actual higher-direct-image base change map for the standard Artin–Schreier
line on every parameter ring. Its target has the character for that ring, extended
by zero into the proper base change of the chosen line compactification. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K S : Type) [CommRing K] [CommRing S] [Algebra K S]
local notation "π" W:arg => Spec.map (CommRingCat.ofHom (Polynomial.C : W →+* Polynomial W))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "a" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K S)))
local notation "sq" => TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial K S
variable (T : TauCeti.Compactification (π K))

/-- Proper compactification of the parameterized standard line induced from the scalar base. -/
def standardLineBaseCompactification : TauCeti.Compactification (π S) :=
  (T.baseChange g).precomp (sq).isoPullback.hom (sq).isoPullback_hom_snd
local notation "W" => standardLineBaseCompactification K S T
local notation "aBar" => pullback.fst T.p g

theorem standardLineOpenCartesian : IsPullback a (W).j T.j aBar := by
  apply (T.isPullback_baseChange g).of_iso' (sq).isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp
  · simp [standardLineBaseCompactification]
  · simp
  · simp

variable {k Λ : Type} [Field k] [Fintype k] [CommRing Λ] [Nontrivial K] [Nontrivial S]
  [Algebra k K] [Algebra k S] [IsScalarTower k K S] (ψ : AddChar k Λ)
local notation "L" A:arg => characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial A) Polynomial.X).1 ψ
local notation "M" => ModuleCat.{0} Λ

/-- The proper-square inverse image agrees with extension by zero of the normalized character. -/
def standardLineCompactPullback :
    (arithmeticPullback aBar M).obj ((extensionByZero T.j Λ).obj (L K)) ≅ (extensionByZero (W).j Λ).obj (L S) := by
  let φ := Polynomial.mapRingHom (algebraMap K S)
  have over (x : k) : φ (algebraMap k (Polynomial K) x) = algebraMap k (Polynomial S) x := by
    change Polynomial.map (algebraMap K S) (Polynomial.C (algebraMap k K x)) = Polynomial.C (algebraMap k S x)
    rw [Polynomial.map_C, IsScalarTower.algebraMap_apply k K S]
  exact (extensionByZeroArithmeticIso (standardLineOpenCartesian K S T) Λ).app _ ≪≫
    (extensionByZero (W).j Λ).mapIso (characterPullback ψ φ over _ _ (Polynomial.map_X _))

/-- The source and target are the actual compactly supported higher direct images,
with the canonical map from the injective-resolution comparison. -/
def standardLineHigherComparison (d : ℕ) :
    (arithmeticPullback g M).obj (((EtaleBaseChange.push T.p Λ).rightDerived d).obj ((extensionByZero T.j Λ).obj (L K))) ⟶
      ((EtaleBaseChange.push (W).p Λ).rightDerived d).obj ((extensionByZero (W).j Λ).obj (L S)) :=
  EtaleBaseChange.higher T.p g aBar (W).p pullback.condition _ d ≫
    ((EtaleBaseChange.push (W).p Λ).rightDerived d).map (standardLineCompactPullback K S T ψ).hom

/-- When the scalar-line group vanishes, degreewise surjectivity of this one proper-square
comparison is equivalent to vanishing of the relative standard-line group. -/
theorem standardLineHigher_zero_iff_epi (d : ℕ)
    (scalar : IsZero (((EtaleBaseChange.push T.p Λ).rightDerived d).obj ((extensionByZero T.j Λ).obj (L K)))) :
    IsZero (((EtaleBaseChange.push (W).p Λ).rightDerived d).obj ((extensionByZero (W).j Λ).obj (L S))) ↔
      Epi (standardLineHigherComparison K S T ψ d) := by
  constructor
  · intro h
    exact h.epi _
  · intro h
    exact IsZero.of_epi_eq_zero (standardLineHigherComparison K S T ψ d)
      (((arithmeticPullback g M).map_isZero scalar).eq_of_src _ _)

end DimensionGrowth.EndpointOrthogonality
