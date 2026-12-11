/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniReducedMember
import all DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniReducedMember
public import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension
public import StacksFrontier.RingTheory.KrullDimension.IntegralExtension

/-! Dimensions and closed points of the reduced arithmetic section. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Bertini Stacks.Bertini.AffineFamily
open scoped TensorProduct
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (V : Submodule k (AffineFamily.sections k R)) [FiniteDimensional k V]
    (K : Type) [Field K] [Algebra k K] (a : Fin (Module.finrank k V) → K)
local notation "D" => family V
local notation "B" => R ⊗[k] K
local notation "P" => reducedBertiniIdeal V K a
local notation "Q" => B ⧸ P
local notation "i" => reducedBertiniInclusion V K a

/-- A closed point in the image has a closed lift when the source is
Jacobson. The closed fibre is nonempty and meets the closed points. -/
theorem exists_closedPoint_lift_in_range {Z X : Scheme.{0}} [JacobsonSpace Z] (g : Z ⟶ X)
    (x : closedPoints X) (h : x.val ∈ Set.range g) : ∃ z : closedPoints Z, g z.val = x.val := by
  obtain ⟨w,hw⟩ := h
  let S := g ⁻¹' {x.val}
  have ne : S.Nonempty := ⟨w,hw⟩
  obtain ⟨v,hv,hc⟩ := nonempty_inter_closedPoints ne (x.property.preimage g.continuous).isLocallyClosed
  exact ⟨⟨v,hc⟩,hv⟩

/-- The reduced section has a closed point over each of the original
closed marks. No rationality of the point in the new constant field is required. -/
theorem reducedBertiniMember_lift_mark [JacobsonSpace (Spec (.of (Q)))]
    (x : closedPoints (Spec (.of R))) (vanish : ∀ w : V, (toSections R).symm (w : AffineFamily.sections k R) ∈ x.val.asIdeal) :
    ∃ z : closedPoints (Spec (.of (Q))), (i ≫ (D).baseChangeToX K) z.val = x.val := by
  let e := pullbackSpecIso k R K
  let b := (D).baseChangeToX K
  let u := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (P)))
  let r : R →+* B := Algebra.TensorProduct.includeLeftRingHom
  have surj : Surjective b := MorphismProperty.pullback_fst _ _
    ((flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2
  obtain ⟨t,ht⟩ := surj.1 x.val
  let p : PrimeSpectrum (B) := e.hom t
  have comm : e.hom ≫ Spec.map (CommRingCat.ofHom r) = b := pullbackSpecIso_hom_fst k R K
  have above : PrimeSpectrum.comap r p = x.val :=
    (congrArg (fun f : (D).baseChange K ⟶ Spec (.of R) ↦ f t) comm).trans ht
  have le := reducedBertiniIdeal_le_above V K a x.val.asIdeal vanish p (le_of_eq (congrArg PrimeSpectrum.asIdeal above).symm)
  have mem : p ∈ Set.range u := by
    change p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (P)))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    exact le
  obtain ⟨w,hw⟩ := mem
  apply exists_closedPoint_lift_in_range
  refine ⟨w,?_⟩
  have eq : (i) ≫ b = u ≫ Spec.map (CommRingCat.ofHom r) := by
    change (u ≫ e.inv) ≫ b = _
    exact (Category.assoc _ _ _).trans (u ≫= pullbackSpecIso_inv_fst k R K)
  rw [eq,Scheme.Hom.comp_apply,hw]
  exact above

/-- The prime radical of a nonzero selected member has height one.
The affine dimension formula and integrality of the constant extension
give a drop of exactly one from the dimension of the original variety. -/
theorem reducedBertiniMember_dimension [Finite k] [Finite K] [IsDomain R] [Algebra.FiniteType k R]
    (geom : GeometricallyIrreducible (structureMap k R)) (ha : a ≠ 0) (prime : (P).IsPrime) :
    ringKrullDim (Q) + 1 = ringKrullDim R := by
  let f := structureMap k R
  have : GeometricallyReduced f := geometricallyReduced_of_isReduced f
  have : GeometricallyIntegral f := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  have : IsIntegral ((D).baseChange K : Scheme.{0}) := GeometricallyIntegral.geometrically_isIntegral _ _ _ ((D).isPullback_baseChange K)
  have dom := (affine_isIntegral_iff (.of (B))).mp (IsIntegral.of_isIso (pullbackSpecIso k R K).hom)
  have : FiniteDimensional k K := Module.Finite.of_finite
  have : Algebra.FiniteType k (B) := Algebra.FiniteType.trans (S:=R) inferInstance inferInstance
  have : IsNoetherianRing (B) := Algebra.FiniteType.isNoetherianRing k (B)
  let J := Ideal.span {affineBertiniMember V K a}
  have minP : (P) ∈ J.minimalPrimes :=
    ⟨⟨prime,Ideal.le_radical⟩,fun q hq _ ↦ hq.1.radical_le_iff.mpr hq.2⟩
  have : J.IsPrincipal := ⟨⟨_,rfl⟩⟩
  have height : (P).height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J (P) minP)
    (Order.one_le_iff_ne_zero.mpr fun zero ↦ reducedBertiniIdeal_ne_bot V K a ha (Ideal.height_eq_zero_iff_eq_bot.mp zero))
  have : FaithfulSMul R (B) := (faithfulSMul_iff_algebraMap_injective R (B)).mpr
    (Algebra.TensorProduct.includeLeft_injective (S:=k) (algebraMap k K).injective)
  exact (Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_add_eq_ringKrullDim k (B) (P) height).trans
    (Algebra.IsIntegral.ringKrullDim_eq R (B)).symm

end DimensionGrowth
