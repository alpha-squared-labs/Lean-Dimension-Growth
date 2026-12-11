/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineArtinFieldShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineArtinShift
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleCharacterStalk

/-! For one free coordinate the original `Claim.nonsplitOrthogonality` endpoint character on the closed
coefficient ideal integrates to its residual character, after any finite
geometric parameter specialization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open ArtinSchreierTwist EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite-coefficient Artin–Schreier character has finite stalk at every
geometric point of the affine base, without choosing a compatible embedding
of the constants in the point in advance. -/
theorem closedCharacter_geometricStalk_finite {k A Ω R : Type} [Field k] [Fintype k]
    [CommRing A] [Algebra k A] [Field Ω] [IsSepClosed Ω] [CommRing R] [Finite R]
    (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k R) (s : Spec (.of Ω) ⟶ Spec (.of A)) :
    Finite (((Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{0} R)).obj (characterSheaf r et ψ)) := by
  obtain ⟨f,rfl⟩ : ∃ f : A →+* Ω, Spec.map (CommRingCat.ofHom f) = s := ⟨(Spec.preimage s).hom,Spec.map_preimage s⟩
  let : Algebra k Ω := (f.comp (algebraMap k A)).toAlgebra
  obtain ⟨z,h⟩ := exists_root k Ω (f r)
  exact Finite.of_equiv R (characterStalkEvaluation r et ψ f (fun _ ↦ rfl) ⟨z,h⟩).symm.toEquiv

/-- A single free variable, after the given specialization of its coefficients. -/
def closedLineSingleCoordinate {A S : Type} [CommRing A] [CommRing S] (φ : A →+* S) :
    Spec (.of (Polynomial S)) ⟶ Spec (.of (Poly A 1)) :=
  Spec.map (CommRingCat.ofHom ((MvPolynomial.uniqueAlgEquiv S (Fin 1)).toRingHom.comp (MvPolynomial.map φ)))

theorem closedLineSingleCoordinate_over {A S : Type} [CommRing A] [CommRing S] (φ : A →+* S) :
    closedLineSingleCoordinate φ ≫ Spec.map (CommRingCat.ofHom (C : A →+* Poly A 1)) =
      standardCompactLineProjection S ≫ Spec.map (CommRingCat.ofHom φ) := by
  rw [closedLineSingleCoordinate,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change (MvPolynomial.uniqueAlgEquiv S (Fin 1)) (MvPolynomial.map φ (C a)) = Polynomial.C (φ a)
  rw [MvPolynomial.map_C]
  exact (MvPolynomial.uniqueAlgEquiv S (Fin 1)).commutes (φ a)

end DimensionGrowth.EndpointOrthogonality
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n t : ℕ} (E : Endpoint k n 1 t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "B" L:arg => Spec (.of L)
local notation "K" => Alg k
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))]
  (S : Type) [CommRing S] (φ : chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)) →+* S)
  {Λ : Type} [CommRing Λ] (ψ : AddChar k Λ)
local notation "M" => ModuleCat.{0} Λ
local notation "g" => Spec.map (CommRingCat.ofHom φ)
local notation "u" => closedLineSingleCoordinate φ
local notation "π" => standardCompactLineProjection S
local notation "W" => standardLineBaseCompactification (Alg k) S (standardLineProjectiveCompactification (Alg k))
local notation "pb" v:arg => arithmeticPullback v M
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "L" => characterSheaf (r) (finiteEtale_fibre k _ (r)).1 ψ
local notation "G" => (pb (g)).obj (L)
local notation "F" => (pb (u)).obj (E.freeChartCharacter h l (Z) Λ ψ)

/-- The inverse image of the actual masked endpoint character on the vanishing
ideal of its free coefficient is the pullback of the residual character on the
specialized parameter scheme. -/
@[no_expose] def incidenceArtinLine_character : (F) ≅ (pb (π)).obj (G) :=
  (pb (u)).mapIso (E.incidenceChart_characterPullback h l D ψ).symm ≪≫
    (arithmeticPullbackSquare M (freeChartProjection (Z) 1) (g) (u) (π)
      (closedLineSingleCoordinate_over φ)).app (L)

include ψ in
private theorem residualFinite [Finite Λ] (s : B (K) ⟶ B S) :
    Finite (((Scheme.pointSmallEtale s).sheafFiber (A := M)).obj (G)) := by
  have := closedCharacter_geometricStalk_finite (r) (finiteEtale_fibre k _ (r)).1 ψ (s ≫ g)
  exact Finite.of_equiv _ (((arithmeticPullbackStalk (g) M s).app (L)).symm.toLinearEquiv.toEquiv)

section Field
variable [Algebra (Alg k) S] [FiniteDimensional (Alg k) S] [NeZero (2 : Alg k)]
variable {Λ' : Type} [Field Λ'] [Finite Λ'] [CharP Λ' 2] (ψ' : AddChar k Λ')
local notation "M'" => ModuleCat.{0} Λ'
local notation "L'" => characterSheaf (r) (finiteEtale_fibre k _ (r)).1 ψ'
local notation "G'" => (arithmeticPullback (g) M').obj (L')
local notation "F'" => (arithmeticPullback (u) M').obj (E.freeChartCharacter h l (Z) Λ' ψ')

/-- After every finite geometric specialization of the actual incidence
chart, the compact integral of the original endpoint sheaf in its single
free coordinate is concentrated in degree two with the residual character. -/
@[no_expose] def incidenceArtinLine_compactShift :
    (chartCompactImage (W) Λ').obj (F') ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B S).smallEtaleTopology M') 2).obj (G') :=
  (chartCompactImage (W) Λ').mapIso (E.incidenceArtinLine_character h l D S φ ψ') ≪≫
    closedLineArtinFieldResidual_compactShift (Alg k) S Λ' (G') (E.residualFinite h l D S φ ψ')

end Field

section Cyclic
variable [Algebra (Alg k) S] [FiniteDimensional (Alg k) S] (m : ℕ)
  (unit : (m : Alg k) ≠ 0) (θ : AddChar k (ZMod m))
local notation "N" => ModuleCat.{0} (ZMod m)
local notation "Lₘ" => characterSheaf (r) (finiteEtale_fibre k _ (r)).1 θ
local notation "Gₘ" => (arithmeticPullback (g) N).obj (Lₘ)
local notation "Fₘ" => (arithmeticPullback (u) N).obj (E.freeChartCharacter h l (Z) (ZMod m) θ)

/-- The same identification on the original closed chart at every invertible
cyclic residue modulus for a character defined at that modulus. -/
@[no_expose] def incidenceArtinLine_cyclicCompactShift :
    (chartCompactImage (W) (ZMod m)).obj (Fₘ) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B S).smallEtaleTopology N) 2).obj (Gₘ) := by
  have : NeZero m := ⟨fun h ↦ unit (by simp [h])⟩
  exact (chartCompactImage (W) (ZMod m)).mapIso (E.incidenceArtinLine_character h l D S φ θ) ≪≫
    closedLineArtinResidual_compactShift (Alg k) S m unit (Gₘ) (E.residualFinite h l D S φ θ)
end Cyclic
end DimensionGrowth.Endpoint
