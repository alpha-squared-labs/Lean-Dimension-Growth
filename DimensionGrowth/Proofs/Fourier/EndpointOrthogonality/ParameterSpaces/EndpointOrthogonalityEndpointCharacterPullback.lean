/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointRelativeSupport
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeometricCharacter

/-! On the incidence and pivot charts the actual module sheaves of the endpoint
are respectively pulled back from the residual character and the standard affine-line
character. The isomorphisms transport the weighted sums of deck translations. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open ArtinSchreierTwist EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A S : Type} [Field k] [Fintype k] [CommRing A] [CommRing S]
  [Algebra k A] [Algebra k S] [Nontrivial A] [Nontrivial S]
  {Λ : Type} [CommRing Λ] (ψ : AddChar k Λ)

/-- Base change of the character for a phase polynomial along a homomorphism of coefficient rings. -/
def characterPullback (φ : A →+* S) (over : ∀ x, φ (algebraMap k A x) = algebraMap k S x)
    (r : A) (s : S) (eq : φ r = s) :
    (arithmeticPullback (Spec.map (CommRingCat.ofHom φ)) (ModuleCat.{0} Λ)).obj
      (characterSheaf r (finiteEtale_fibre k A r).1 ψ) ≅ characterSheaf s (finiteEtale_fibre k S s).1 ψ := by
  letI : Algebra A S := φ.toAlgebra
  exact geometricCharacterSheafIso Λ _ r s _ _ ψ (coverBaseSiteIso r s eq _ _) (coverBaseSiteIso_deck r s eq over _ _)

/-- The normalized line character over any parameter ring is the actual base change
of the standard character over the finite field. -/
def standardLineCharacterBaseChange (S : Type) [CommRing S] [Nontrivial S] [Algebra k S] :
    let φ := Polynomial.mapRingHom (algebraMap k S)
    (arithmeticPullback (Spec.map (CommRingCat.ofHom φ)) (ModuleCat.{0} Λ)).obj
      (characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial k) Polynomial.X).1 ψ) ≅
        characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial S) Polynomial.X).1 ψ := by
  intro φ
  apply characterPullback ψ φ
  · intro x
    change Polynomial.map (algebraMap k S) (Polynomial.C x) = Polynomial.C (algebraMap k S x)
    exact Polynomial.map_C (algebraMap k S)
  · exact Polynomial.map_X (algebraMap k S)

end DimensionGrowth.EndpointOrthogonality
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality ArtinSchreierTwist EtaleCompactSections
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2)) {Λ : Type} [CommRing Λ] (ψ : AddChar k Λ)
local notation "v" => E.freeCoefficientPolynomial h l

/-- On the full scheme-theoretic incidence chart the original character sheaf is the
inverse image of the residual character under the projection of all free coordinates. -/
def incidenceChart_characterPullback [Nontrivial (chartRing (incidenceChart D v))] :
    let Z := incidenceChart D v
    let r := chartMap Z (E.scalarSlicePolynomial h l 0)
    (arithmeticPullback (freeChartProjection Z f) (ModuleCat.{0} Λ)).obj
      (characterSheaf r (finiteEtale_fibre k _ r).1 ψ) ≅ E.freeChartCharacter h l Z Λ ψ := by
  intro Z r
  apply characterPullback ψ (C : chartRing Z →+* Poly (chartRing Z) f) (fun _ ↦ rfl)
  have vanish (i : Fin f) : chartMap Z (v i)=0 := chartMap_equation Z (by simp [Z,incidenceChart])
  simp [freeVariablePolynomial,vanish,r]

/-- The original relative compact image on the incidence chart is the compact image of
an actual pullback of the residual character over the same parameter scheme. -/
def incidenceChart_compactResidual [Nontrivial (chartRing (incidenceChart D v))] :
    let Z := incidenceChart D v
    let T := freeChartCompactification Z f
    let r := chartMap Z (E.scalarSlicePolynomial h l 0)
    (relativeCompactImage T.p Λ T.j).obj (E.freeChartCharacter h l Z Λ ψ) ≅
      (relativeCompactImage T.p Λ T.j).obj ((arithmeticPullback (freeChartProjection Z f) (ModuleCat.{0} Λ)).obj
        (characterSheaf r (finiteEtale_fibre k _ r).1 ψ)) := by
  intro Z T r
  exact (relativeCompactImage T.p Λ T.j).mapIso (E.incidenceChart_characterPullback h l D ψ).symm

/-- On a unit pivot chart there is a base coordinate isomorphism over the remaining free
variables which carries the standard character of `X` back to the original sheaf. -/
theorem unitChart_characterPullback (i : Fin f) [Nontrivial (chartRing (unitChart D v i))] :
    let U := unitChart D v i
    let R := chartRing U
    let A := MvPolynomial {j : Fin f // j≠i} R
    ∃ e : Polynomial A ≃+* Poly R f,
      (∀ b : A, e (Polynomial.C b) = (freePivotEquiv (A:=R) i).symm (Polynomial.C b)) ∧
      e Polynomial.X = MvPolynomial.map (chartMap U) (E.freeVariablePolynomial h l) ∧
      Nonempty ((arithmeticPullback (Spec.map (CommRingCat.ofHom e.toRingHom)) (ModuleCat.{0} Λ)).obj
        (characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial A) Polynomial.X).1 ψ) ≅
          E.freeChartCharacter h l U Λ ψ) := by
  intro U R A
  let peel := freePivotEquiv (A:=R) i
  let P := MvPolynomial.map (chartMap U) (E.freeVariablePolynomial h l)
  obtain ⟨u,b,linear,_⟩ := E.unitChart_coverLine h l D i
  let shift := endpointAffineParameter u b
  let e := shift.toRingEquiv.trans peel.symm.toRingEquiv
  have coeff (a : A) : e (Polynomial.C a) = peel.symm (Polynomial.C a) :=
    congrArg peel.symm (shift.commutes a)
  have gen : e Polynomial.X = P := by
    apply peel.injective
    change peel (peel.symm (shift Polynomial.X)) = peel P
    rw [peel.apply_symm_apply]
    exact (endpointAffineParameter_X u b).trans linear.symm
  refine ⟨e,coeff,gen,⟨characterPullback ψ e.toRingHom (fun x ↦ ?_) _ _ gen⟩⟩
  change e (Polynomial.C (C (algebraMap k R x))) = C (algebraMap k R x)
  exact (coeff _).trans (peel.symm.commutes (algebraMap k R x))

end DimensionGrowth.Endpoint
