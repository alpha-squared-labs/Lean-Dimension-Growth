/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioFiberComponents
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSchemePullback
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveQuotients
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The map on actual geometric fibre automorphisms for the two quadratic ratio covers. -/

public noncomputable section
open CategoryTheory CommAlgCat Polynomial
open scoped TensorProduct
namespace DimensionGrowth

universe u

/-- Generic-point surjectivity for the affine étale fundamental group. Connected finite
étale algebras that stay integral after base change give transitive actions on their generic
geometric points. Compactness then lifts the complete fibre automorphism. -/
theorem finiteEtale_genericFiberMap_surjective (R S L Ω : Type u)
    [CommRing R] [IsNoetherianRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Field L] [Algebra S L] [IsFractionRing S L] [Field Ω] [Algebra L Ω] [Normal L Ω]
    [Algebra R Ω] [Algebra S Ω] [IsScalarTower S L Ω] [IsScalarTower R S Ω]
    (domain : ∀ (B : FiniteEtale.{u} R) [ConnectedSpace (PrimeSpectrum B)], IsDomain (S ⊗[R] B)) :
    Function.Surjective (finiteEtale_fiberMap R S Ω) := by
  apply finiteEtale_fiberMap_surjective_of_pointwise
  intro τ A x
  obtain ⟨B,hB,f,b,hb⟩ := finiteEtale_pointedComponent R Ω A.unop x
  let y : B →ₐ[R] Ω := τ.asIso.hom.app (.op B) b
  let D := S ⊗[R] B
  have : IsDomain D := domain B
  let lift := Algebra.TensorProduct.liftEquivRight R S B Ω
  obtain ⟨g,hg⟩ := finiteEtale_genericPoints_conjugate S L Ω D (lift b) (lift y)
  let σ := finiteEtale_fiberPostcomp S Ω (g.restrictScalars S)
  have hσ : (finiteEtale_fiberMap R S Ω σ).asIso.hom.app (.op B) b = y := by
    rw [finiteEtale_fiberMap_postcomp]
    apply AlgHom.ext
    intro z
    have he := hg (1 ⊗ₜ[R] z)
    change g (algebraMap S Ω 1 * b z) = algebraMap S Ω 1 * y z at he
    change g (b z) = y z
    simpa only [map_one, one_mul] using he
  refine ⟨σ, ?_⟩
  let b' : (FiniteEtale.fiber R Ω).obj (.op B) := b
  have hx : (FiniteEtale.fiber R Ω).map f.op b' = x := hb
  rw [← hx, NatTrans.naturality_apply, NatTrans.naturality_apply, hσ]

/-- Coordinate ring of either of the two quadratic covers of the punctured line. -/
abbrev ratioTorusSource {k : Type u} [Field k] (U : k) (conic : Bool) :=
  AdjoinRoot (X ^ 2 - (X - C (ratioTorusCoefficient U conic)))

/-- Both ratio curves have integral coordinate rings in every odd characteristic. -/
theorem ratioTorusSource_domain {k : Type u} [Field k] [IsAlgClosed k] (U : k) (hU : U ≠ 0)
    (odd : (2 : k) ≠ 0) (conic : Bool) : IsDomain (ratioTorusSource U conic) := by
  have := ratioTorus_tensorDomain U hU odd conic (LaurentPolynomial k)
  let e := (Algebra.TensorProduct.lid (LaurentPolynomial k) (ratioTorusSource U conic)).symm
  exact e.injective.isDomain e.toRingHom

section
variable {k : Type u} [Field k] [IsAlgClosed k]
    (U : k) (hU : U ≠ 0) (odd : (2 : k) ≠ 0) (conic : Bool) (L Ω : Type u)
    [Field L] [Algebra (ratioTorusSource U conic) L] [IsFractionRing (ratioTorusSource U conic) L]
    [Field Ω] [Algebra L Ω] [Normal L Ω] [Algebra (LaurentPolynomial k) Ω]
    [Algebra (ratioTorusSource U conic) Ω] [IsScalarTower (ratioTorusSource U conic) L Ω]
    [IsScalarTower (LaurentPolynomial k) (ratioTorusSource U conic) Ω]

include hU odd L in
/-- Pullback on fibre automorphisms is surjective for any normal extension of the source
function field. A separably closed choice gives the common geometric generic point. -/
theorem ratioTorus_geometricFundamentalGroup_surjective :
    Function.Surjective (finiteEtale_fiberMap (LaurentPolynomial k) (ratioTorusSource U conic) Ω) := by
  let R := LaurentPolynomial k
  let S := ratioTorusSource U conic
  have h (B : FiniteEtale.{u} R) [ConnectedSpace (PrimeSpectrum B)] : IsDomain (S ⊗[R] B) := by
    have := ratioTorus_tensorDomain U hU odd conic B
    let e := Algebra.TensorProduct.comm R S B
    exact e.injective.isDomain e.toRingHom
  have : IsDomain S := ratioTorusSource_domain U hU odd conic
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers (X : k[X])) R inferInstance
  exact finiteEtale_genericFiberMap_surjective R S L Ω h

include hU odd L in
/-- One-dimensional quotients descend along these actual ratio morphisms. Under an inner
base point change the character of the quotient stays fixed. -/
theorem ratioTorus_geometricQuotient_descends {K V : Type*} [Field K] [TopologicalSpace Kˣ]
    [AddCommGroup V] [Module K V]
    (M : Representation K (Aut (FiniteEtale.fiber.{u} (LaurentPolynomial k) Ω)) V)
    (χ : Aut (FiniteEtale.fiber.{u} (ratioTorusSource U conic) Ω) →* Kˣ)
    (q : V →ₗ[K] K) (surj : Function.Surjective q)
    (eqv : ∀ g x, q (M (finiteEtale_fiberMap (LaurentPolynomial k) (ratioTorusSource U conic) Ω g) x) =
      (χ g : K) * q x) :
    let π := finiteEtale_fiberMap (LaurentPolynomial k) (ratioTorusSource U conic) Ω
    ∃ χ₀ : Aut (FiniteEtale.fiber.{u} (LaurentPolynomial k) Ω) →* Kˣ,
      χ₀.comp π = χ ∧ (Continuous χ → Continuous χ₀) ∧
        ∀ (σ : _ →* _) b, (∀ g, π (σ g) = b * π g * b⁻¹) → χ.comp σ = χ := by
  let π := finiteEtale_fiberMap (LaurentPolynomial k) (ratioTorusSource U conic) Ω
  have onto := ratioTorus_geometricFundamentalGroup_surjective U hU odd conic L Ω
  obtain ⟨χ₀, hc, hi⟩ := ratioCurve_quotient_descends π onto M χ q surj eqv
  refine ⟨χ₀, hc, ?_, hi⟩
  intro ht
  apply (Topology.IsQuotientMap.of_surjective_continuous onto
    (finiteEtale_fiberMap_continuous _ _ _)).continuous_iff.mpr
  change Continuous (χ₀.comp π)
  rwa [hc]

end

/-- At the canonical common geometric generic point, obtained by taking an algebraic closure
of the function field of the source, the homomorphism is surjective for both equations. -/
theorem ratioTorus_algebraicClosure_surjective {k : Type u} [Field k] [IsAlgClosed k]
    (U : k) (hU : U ≠ 0) (odd : (2 : k) ≠ 0) (conic : Bool) :
    letI : IsDomain (ratioTorusSource U conic) := ratioTorusSource_domain U hU odd conic
    Function.Surjective (finiteEtale_fiberMap (LaurentPolynomial k) (ratioTorusSource U conic)
      (AlgebraicClosure (FractionRing (ratioTorusSource U conic)))) := by
  let := ratioTorusSource_domain U hU odd conic
  exact ratioTorus_geometricFundamentalGroup_surjective U hU odd conic
    (FractionRing (ratioTorusSource U conic)) (AlgebraicClosure _)

section Deck
variable {k : Type u} [Field k] (U : k) (conic : Bool)
local notation "R" => LaurentPolynomial k
local notation "P" => X ^ 2 - (X - C (ratioTorusCoefficient U conic))
local notation "S" => ratioTorusSource (k := k) U conic
local notation "ρ" => AdjoinRoot.root (P)

private def ratioConjugate : (S) →ₐ[R] (S) :=
  AdjoinRoot.liftAlgHom (P) (Algebra.ofId R (S)) (1 - ρ) (by
    have h := AdjoinRoot.eval₂_root (P)
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h ⊢
    change (1 - ρ) ^ 2 - (1 - ρ - AdjoinRoot.of (P) _) = 0
    linear_combination h)

private theorem ratioConjugate_root : ratioConjugate U conic (ρ) = 1 - ρ :=
  AdjoinRoot.liftAlgHom_root ..

private theorem ratioConjugate_square :
    (ratioConjugate U conic).comp (ratioConjugate U conic) = AlgHom.id R (S) := by
  apply AdjoinRoot.algHom_ext
  simp [ratioConjugate_root, AlgHom.comp_apply]

/-- On either ratio cover the involution fixes the punctured-line coordinate
and exchanges the two roots of the defining quadratic. -/
def ratioTorusDeck : (S) ≃ₐ[R] (S) :=
  AlgEquiv.ofAlgHom (ratioConjugate U conic) _ (ratioConjugate_square U conic) (ratioConjugate_square U conic)

theorem ratioTorusDeck_root : ratioTorusDeck U conic (ρ) = 1 - ρ := ratioConjugate_root U conic

theorem ratioTorusDeck_involutive : Function.Involutive (ratioTorusDeck U conic) :=
  fun x ↦ DFunLike.congr_fun (ratioConjugate_square U conic) x

/-- Lift the deck transformation to the common geometric generic point.
Its square on the algebraic closure can depend on the lift. -/
def ratioTorusGeometricDeck [IsDomain (S)] :
    AlgebraicClosure (FractionRing (S)) ≃+* AlgebraicClosure (FractionRing (S)) :=
  IsAlgClosure.equivOfEquiv _ _ (IsFractionRing.ringEquivOfRingEquiv
    (K := FractionRing (S)) (L := FractionRing (S)) (ratioTorusDeck U conic).toRingEquiv)

variable [IsDomain (ratioTorusSource U conic)]

/-- The chosen geometric generic point, on affine coordinate functions. -/
def ratioTorusGeometricPoint : (S) →+* AlgebraicClosure (FractionRing (S)) :=
  (algebraMap (FractionRing (S)) _).comp (algebraMap (S) (FractionRing (S)))

local notation "j" => ratioTorusGeometricPoint U conic

theorem ratioTorusGeometricDeck_coordinate (x : S) :
    ratioTorusGeometricDeck U conic ((j) x) = (j) (ratioTorusDeck U conic x) := by
  unfold ratioTorusGeometricDeck ratioTorusGeometricPoint
  rw [RingHom.comp_apply, IsAlgClosure.equivOfEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

/-- For any coefficient on the torus the two generic phases differ by
`κ(1-2ρ)`, on the actual geometric point of either ratio cover. -/
theorem ratioTorusGeometricDeck_phase (κ : R) :
    let c := algebraMap R (S) κ
    ratioTorusGeometricDeck U conic ((j) (c * ρ)) - (j) (c * ρ) = (j) (c * (1 - 2 * ρ)) := by
  intro c
  rw [ratioTorusGeometricDeck_coordinate, ← map_sub]
  apply congrArg (j)
  rw [map_mul, ratioTorusDeck_root, show ratioTorusDeck U conic c = c from (ratioTorusDeck U conic).commutes κ]
  ring

local notation "L" => FractionRing (ratioTorusSource (k := k) U conic)
local notation "Ω" => AlgebraicClosure (L)

private theorem deck_on_scalar (x : S) : ratioTorusGeometricDeck U conic (algebraMap (S) (Ω) x) =
    algebraMap (S) (Ω) (ratioTorusDeck U conic x) := by
  simpa only [ratioTorusGeometricPoint, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    using ratioTorusGeometricDeck_coordinate U conic x

/-- The chosen lift fixes the base torus, and hence acts on its finite étale fibre. -/
def ratioTorusBaseDeck : (Ω) ≃ₐ[R] (Ω) :=
  AlgEquiv.ofCommutes (ratioTorusGeometricDeck U conic) fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R (S) (Ω), deck_on_scalar, AlgEquiv.commutes]

/-- Conjugating a generic Galois element by the lifted deck transformation
again fixes the source curve. -/
def ratioTorusDeckConjugate (g : (Ω) ≃ₐ[S] (Ω)) : (Ω) ≃ₐ[S] (Ω) :=
  let δ := ratioTorusGeometricDeck U conic
  AlgEquiv.ofCommutes (δ.symm.trans (g.toRingEquiv.trans δ)) fun r ↦ by
    change δ (g (δ.symm (algebraMap (S) (Ω) r))) = _
    have h : δ.symm (algebraMap (S) (Ω) r) = algebraMap (S) (Ω) ((ratioTorusDeck U conic).symm r) := by
      apply δ.injective
      rw [RingEquiv.apply_symm_apply, deck_on_scalar, AlgEquiv.apply_symm_apply]
    rw [h, g.commutes, deck_on_scalar, AlgEquiv.apply_symm_apply]

/-- A descended character on either ratio curve takes the same value on
each generic Galois element and its conjugate by the actual deck lift. -/
theorem ratioTorus_descendedCharacter_deck {B : Type*} [CommGroup B]
    (χ : Aut (FiniteEtale.fiber.{u} R (Ω)) →* B) (g : (Ω) ≃ₐ[S] (Ω)) :
    let π := finiteEtale_fiberMap R (S) (Ω)
    χ (π (finiteEtale_fiberPostcomp (S) (Ω) (ratioTorusDeckConjugate U conic g))) =
      χ (π (finiteEtale_fiberPostcomp (S) (Ω) g)) := by
  intro π
  let d := finiteEtale_fiberPostcomp R (Ω) (ratioTorusBaseDeck U conic)
  let s := finiteEtale_fiberPostcomp (S) (Ω) g
  let t := finiteEtale_fiberPostcomp (S) (Ω) (ratioTorusDeckConjugate U conic g)
  have h : π t * d = d * π s := by
    ext A x
    simp only [Aut.mul_asIso, Iso.trans_hom, NatTrans.comp_app, FintypeCat.comp_apply, d]
    let x' : A.unop →ₐ[R] (Ω) := x
    rw [finiteEtale_fiberPostcomp_apply R (Ω) (ratioTorusBaseDeck U conic) A x',
      finiteEtale_fiberPostcomp_apply R (Ω) (ratioTorusBaseDeck U conic) A ((π s).asIso.hom.app A x')]
    rw [finiteEtale_fiberMap_postcomp R (S) (Ω) (ratioTorusDeckConjugate U conic g) A,
      finiteEtale_fiberMap_postcomp R (S) (Ω) g A]
    apply AlgHom.ext
    intro y
    change (ratioTorusGeometricDeck U conic)
      (g ((ratioTorusGeometricDeck U conic).symm ((ratioTorusGeometricDeck U conic) (x' y)))) =
        (ratioTorusGeometricDeck U conic) (g (x' y))
    rw [RingEquiv.symm_apply_apply]
  exact mul_right_cancel (show χ (π t) * χ d = χ (π s) * χ d by
    rw [← map_mul, h, map_mul, mul_comm])

/-- Every one-dimensional quotient of a representation pulled back from
the torus is invariant on generic Galois elements under this deck action. -/
theorem ratioTorus_quotientCharacter_deck [IsAlgClosed k] (hU : U ≠ 0) (odd : (2 : k) ≠ 0)
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M : Representation K (Aut (FiniteEtale.fiber.{u} R (Ω))) V)
    (χ : Aut (FiniteEtale.fiber.{u} (S) (Ω)) →* Kˣ)
    (q : V →ₗ[K] K) (surj : Function.Surjective q)
    (eqv : ∀ g x, q (M (finiteEtale_fiberMap R (S) (Ω) g) x) = (χ g : K) * q x)
    (g : (Ω) ≃ₐ[S] (Ω)) :
    χ (finiteEtale_fiberPostcomp (S) (Ω) (ratioTorusDeckConjugate U conic g)) =
      χ (finiteEtale_fiberPostcomp (S) (Ω) g) := by
  let π := finiteEtale_fiberMap R (S) (Ω)
  have onto := ratioTorus_geometricFundamentalGroup_surjective U hU odd conic (L) (Ω)
  obtain ⟨χ₀, comp, _⟩ := ratioCurve_quotient_descends π onto M χ q surj eqv
  rw [← comp]
  exact ratioTorus_descendedCharacter_deck U conic χ₀ g

end Deck

end DimensionGrowth
