/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniDivisorGeometry

/-! The reduced affine member of a marked arithmetic linear system.
Its structure morphism over the coefficient field is geometrically
irreducible, and its pullback of the original cover is irreducible. -/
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

/-- The Bertini hypotheses include a point outside the vanishing locus
of one of the three distinguished sections. -/
theorem markedBertini_finrank_pos (h : (D).Hypotheses) : 0 < Module.finrank k V := by
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨h.v₁,fun zero ↦ h.Z_not_subset fun x _ ↦ ?_⟩
  rw [zero,mem_divisorSet_family]
  change (toSections R).symm (0 : AffineFamily.sections k R) ∈ x.asIdeal
  rw [toSections_symm_zero (k:=k)]
  exact x.asIdeal.zero_mem

/-- The radical ideal defining the reduced member in the tensor product chart. -/
def reducedBertiniIdeal : Ideal (B) := (Ideal.span {affineBertiniMember V K a}).radical
local notation "P" => reducedBertiniIdeal V K a
local notation "Q" => B ⧸ P

/-- The closed immersion of the radical quotient into the true base change. -/
def reducedBertiniInclusion : Spec (.of (Q)) ⟶ (D).baseChange K :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (P))) ≫ (pullbackSpecIso k R K).inv

instance : IsClosedImmersion (reducedBertiniInclusion V K a) := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (P)))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact IsClosedImmersion.comp i (pullbackSpecIso k R K).inv

/-- The reduction has exactly the arithmetic divisor's support. -/
theorem reducedBertiniInclusion_range : Set.range (reducedBertiniInclusion V K a) =
    ((D).specializedDivisor K a).supportSet := by
  let e := pullbackSpecIso k R K
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (P)))
  have range : Set.range i = PrimeSpectrum.zeroLocus {affineBertiniMember V K a} := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (P))) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,reducedBertiniIdeal,
      PrimeSpectrum.zeroLocus_radical,PrimeSpectrum.zeroLocus_span]
  change Set.range (e.inv ∘ i) = _
  rw [Set.range_comp,range,←arithmeticBertiniDivisor_tensorSupport V K a]
  exact Set.image_preimage_eq _ (Scheme.homeoOfIso e.symm).surjective

/-- The ideal vanishes at every prime above any original marked point. -/
theorem reducedBertiniIdeal_le_above (m : Ideal R) (vanish : ∀ w : V, (toSections R).symm (w : AffineFamily.sections k R) ∈ m)
    (p : PrimeSpectrum (B)) (above : m ≤ p.asIdeal.comap Algebra.TensorProduct.includeLeftRingHom) :
    (P) ≤ p.asIdeal :=
  p.isPrime.radical_le_iff.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (affineBertiniMember_mem_above V K a m vanish p.asIdeal above)))

/-- A nonzero coefficient tuple cuts a nonzero radical ideal. -/
theorem reducedBertiniIdeal_ne_bot (ha : a ≠ 0) : (P) ≠ ⊥ := by
  intro eq
  have mem : affineBertiniMember V K a ∈ P := Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))
  rw [eq] at mem
  exact ha ((affineBertiniMember_eq_zero_iff V K a).mp mem)

/-- A geometrically irreducible selected section gives a prime radical ideal,
and its actual reduced quotient is geometrically irreducible. -/
theorem reducedBertiniMember_geometricallyIrreducible (Ω : Type) [Field Ω]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω] [IsSepClosure K Ω]
    (geom : let A := (D).baseChangeFamily Ω
      IsIrreducible (A.divisorSet (∑ j, (show A.k from algebraMap K Ω (a (finCongr ((D).finrank_baseChangeFamily Ω) j))) • A.basis j))) :
    GeometricallyIrreducible (reducedBertiniInclusion V K a ≫ (D).baseChangeToSpec K) ∧ (P).IsPrime := by
  let i := reducedBertiniInclusion V K a
  have h := geometricallyIrreducible_bertiniClosedModel (D) a i (reducedBertiniInclusion_range V K a) (Ω:=Ω) geom
  have : IrreducibleSpace (Spec (.of (Q))) := GeometricallyIrreducible.irreducibleSpace_of_subsingleton (i ≫ (D).baseChangeToSpec K)
  have red : IsReduced (Q) := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have dom := (affine_isIntegral_iff (.of (Q))).mp (isIntegral_of_irreducibleSpace_of_isReduced _)
  exact ⟨h,(Ideal.Quotient.isDomain_iff_prime _).mp dom⟩

/-- The pullback of the original cover along the reduced member is the
same scheme-theoretic pullback as restriction of its field extension. -/
theorem reducedBertiniMember_irreducibleCover {Y : Scheme.{0}} (g : Y ⟶ (D).X)
    (arith : IsIrreducible (pullback.snd g ((D).baseChangeToX K) ⁻¹' ((D).specializedDivisor K a).supportSet)) :
    IrreducibleSpace (pullback (reducedBertiniInclusion V K a ≫ (D).baseChangeToX K) g : Scheme.{0}) := by
  let i := reducedBertiniInclusion V K a
  let b := (D).baseChangeToX K
  rw [←reducedBertiniInclusion_range V K a] at arith
  have : IrreducibleSpace (pullback i (pullback.snd g b) : Scheme.{0}) :=
    irreducibleSpace_pullback_closed i _ arith
  let s := (IsPullback.of_hasPullback i (pullback.snd g b)).flip.paste_horiz (IsPullback.of_hasPullback g b)
  exact (Scheme.homeoOfIso s.flip.isoPullback).irreducibleSpace_iff.mp inferInstance

end DimensionGrowth
