/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilTwoTorsionIrreducible
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierParameterLocalization
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.ParameterProductCurveComponents
public import TauCeti.RingTheory.AdjoinRoot.Basic

/-! Geometric integrality of the entire product of the nonzero two-torsion
cover and the additive cover on the original discriminant open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped TensorProduct
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections
set_option quotPrecheck false

/-- For a monic polynomial, divisibility descends along an injection of
coefficient rings. Hence primeness descends from a larger field. -/
theorem monic_prime_of_irreducible_image {A L : Type} [CommRing A] [Field L] (f : A →+* L)
    (inj : Function.Injective f) {P : A[X]} (mon : P.Monic) (irr : Irreducible ((P).map f)) : Prime P := by
  have pr := irr.prime
  refine ⟨fun h ↦ pr.ne_zero (h ▸ Polynomial.map_zero _),fun h ↦ pr.not_isUnit (h.map (Polynomial.mapRingHom f)),?_⟩
  intro a b dvd
  have mapped := (map_dvd_map f inj mon).mpr dvd
  rw [Polynomial.map_mul] at mapped
  exact (pr.dvd_or_dvd mapped).imp (map_dvd_map f inj mon).mp (map_dvd_map f inj mon).mp

variable (k : Type) [Field k] [Fintype k] [NeZero (3:k)]
  {K : Type} [Field K] [Algebra k K] [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
local notation "q" => Fintype.card k
local notation "T" => (X^q - X : K[X])
local notation "D" => fixedSquareDiscriminant m d e
local notation "A" => Ring m d e
local notation "E" => ArtinSchreierTwist.Cover k (parameter m d e)
local notation "W" => equation m d e
local notation "P" => EllipticHalving.cubic (W).a₂ (W).a₄ (W).a₆

theorem three_not_dvd_field_card : ¬ 3 ∣ Fintype.card k := by
  obtain ⟨n,hp,eq⟩ := FiniteField.card k (ringChar k)
  rw [eq]
  intro h
  have h3 := Nat.prime_three.dvd_of_dvd_pow h
  have charEq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
  have hz := CharP.cast_eq_zero k (ringChar k)
  rw [← charEq] at hz
  exact NeZero.ne (3:k) (by exact_mod_cast hz)

/-- Embed the additive cover's entire principal-open coordinate ring
in the function field of its generator. -/
theorem parameterCover_functionFieldEmbedding : ∃ f : E →+* RatFunc K, Function.Injective f ∧
    ∀ p : K[X], f (algebraMap A E (algebraMap K[X] A p)) = algebraMap K[X] (RatFunc K) (p.comp T) := by
  let B := Localization.Away ((D).comp T)
  obtain ⟨iso,ep,_⟩ := ArtinSchreierTwist.parameterCover_localization k D
  let φ := algebraMap K[X] (RatFunc K)
  have inj : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have nz : (D).comp T ≠ 0 := by
    intro h
    obtain h₁ | ⟨_,hc⟩ := Polynomial.comp_eq_zero_iff.mp h
    · exact discriminant_ne_zero m d e h₁
    · have deg := congrArg Polynomial.natDegree hc
      rw [natDegree_X_pow_sub_X Fintype.one_lt_card,natDegree_C] at deg
      exact Fintype.card_ne_zero deg
  have unit : IsUnit (φ ((D).comp T)) := Ne.isUnit (fun h ↦ nz (inj (h.trans (map_zero _).symm)))
  let g : B →+* RatFunc K := IsLocalization.Away.lift _ unit
  have emb : Function.Injective g := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (.powers ((D).comp T)) g).mpr
    intro x y
    constructor
    · exact congrArg g
    · intro h
      simp only [show ∀ p, g (algebraMap K[X] B p) = φ p from IsLocalization.Away.lift_eq _ unit] at h
      exact congrArg _ (inj h)
  exact ⟨g.comp iso.toRingHom,emb.comp iso.injective,fun p ↦ by
    change g (iso (AdjoinRoot.of _ _)) = _
    rw [ep]
    exact IsLocalization.Away.lift_eq _ unit _⟩

/-- The coordinate ring of the actual product is a domain for arbitrary
base extensions K of k of characteristic different from two and three. -/
theorem modTwoProduct_tensorDomain : IsDomain (E ⊗[A] AdjoinRoot P) := by
  obtain ⟨f,inj,over⟩ := parameterCover_functionFieldEmbedding k m d e
  let φ := f.comp (algebraMap A E)
  let t := algebraMap K[X] (RatFunc K) T
  have param : φ.comp (algebraMap K[X] A) = eval₂RingHom RatFunc.C t := by
    apply Polynomial.ringHom_ext
    · intro a
      change f (algebraMap A E (algebraMap K[X] A (C a))) = _
      rw [over,C_comp,RatFunc.algebraMap_C]; simp
    · change f (algebraMap A E (algebraMap K[X] A X)) = _
      rw [over,X_comp]; simp [t]
  have model := fibre m d e RatFunc.C t φ param
  have image : Irreducible (((P).map (algebraMap A E)).map f) := by
    rw [Polynomial.map_map]
    change Irreducible ((P).map φ)
    simp only [EllipticHalving.cubic,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_mul,Polynomial.map_C]
    have irr := FixedSquareEllipticInfinity.twoTorsionCubic_irreducible m d e T (by
      rw [natDegree_X_pow_sub_X Fintype.one_lt_card]; exact three_not_dvd_field_card k)
    change Irreducible (EllipticHalving.cubic ((fixedSquareDoubleCover _ _ _ t).curve.a₂)
      ((fixedSquareDoubleCover _ _ _ t).curve.a₄) ((fixedSquareDoubleCover _ _ _ t).curve.a₆)) at irr
    rw [← model] at irr
    exact irr
  let Q := (P).map (algebraMap A E)
  have : IsDomain (AdjoinRoot Q) := AdjoinRoot.isDomain_of_prime
    (monic_prime_of_irreducible_image f inj ((EllipticHalving.cubic_degree ..).1.map _) image)
  let a := AdjoinRoot.algebraTensorAlgEquiv E P
  exact Function.Injective.isDomain a.toRingHom a.injective

/-- The finite étale cover of degree 3q has just one geometric integral
component, including for exceptional choices of the pencil coefficients. -/
theorem modTwoProductCover_integral : IsIntegral (modTwoProductCover m d e k).left := by
  have := modTwoProduct_tensorDomain k m d e
  let V := primitiveTwoCover m d e
  let Z := ArtinSchreierTwist.siteObject k (parameter m d e) (ArtinSchreierTwist.parameterCover_etale_over k m d e)
  let a := (coverProduct_isPullback V Z).flip.isoPullback ≪≫ pullbackSpecIso A E (AdjoinRoot P)
  exact IsIntegral.of_isIso a.inv

end DimensionGrowth.FixedSquareEllipticOpen
