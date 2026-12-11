/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectedScrolls
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Derivation.Ideal

/-! A nonvanishing Jacobian minor generates the localized prime of a
height-two component. The final statement clears the denominator in the
original polynomial ring. -/

public noncomputable section
open Module MvPolynomial IsLocalRing
namespace DimensionGrowth

private theorem cotangent_pair_independent {k B : Type*} [CommRing k] [CommRing B]
    [Algebra k B] [IsLocalRing B] (q g : maximalIdeal B) (D : Derivation k B B)
    (regular : D q ∉ maximalIdeal B) (kill : D g = 0) (linear : (g : B) ∉ maximalIdeal B ^ 2) :
    LinearIndependent (ResidueField B) ![toCotangentSpace B q, toCotangentSpace B g] := by
  apply linearIndependent_fin2.mpr
  constructor
  · exact fun h ↦ linear (((maximalIdeal B).toCotangent_eq_zero g).mp h)
  · intro a rel
    obtain ⟨b,rfl⟩ := residue_surjective a
    change residue B b • toCotangentSpace B g = toCotangentSpace B q at rel
    rw [← (toCotangentSpace B).map_smulₛₗ] at rel
    have square := (maximalIdeal B).toCotangent_eq.mp rel
    have tangent := D.apply_mem_of_mem_sq square
    change D (b * (g : B) - q) ∈ maximalIdeal B at tangent
    rw [map_sub,D.leibniz,kill,smul_zero,zero_add,smul_eq_mul] at tangent
    apply regular
    simpa only [sub_sub_cancel] using
      (maximalIdeal B).sub_mem ((maximalIdeal B).mul_mem_right (D b) g.property) tangent

variable {k : Type*} [Field k] {n : ℕ} {Q G : Poly k n}

/-- For any prime of height at most two containing the two equations,
an invertible Jacobian minor makes them generate its maximal ideal
after localization. This holds over any field and in every characteristic. -/
theorem jacobianPair_localizes_to_prime (P : Ideal (Poly k n)) [P.IsPrime]
    (hq : Q ∈ P) (hg : G ∈ P) (height : P.height ≤ 2) {i j : Fin n}
    (minor : pderiv i Q * pderiv j G - pderiv j Q * pderiv i G ∉ P) :
    (Ideal.span {Q,G}).map (algebraMap _ (Localization.AtPrime P)) =
      P.map (algebraMap _ (Localization.AtPrime P)) := by
  let B := Localization.AtPrime P
  let φ := algebraMap (Poly k n) B
  let m := maximalIdeal B
  let q : m := ⟨φ Q,(IsLocalization.AtPrime.to_map_mem_maximal_iff B P Q).mpr hq⟩
  let g : m := ⟨φ G,(IsLocalization.AtPrime.to_map_mem_maximal_iff B P G).mpr hg⟩
  let δ : Derivation k (Poly k n) (Poly k n) := pderiv j G • pderiv i - pderiv i G • pderiv j
  let ε : Derivation k (Poly k n) (Poly k n) := pderiv i Q • pderiv j - pderiv j Q • pderiv i
  have eQ : δ Q = pderiv i Q * pderiv j G - pderiv j Q * pderiv i G := by
    simp only [δ,sub_apply,smul_apply,smul_eq_mul]
    ring
  have eG : ε G = pderiv i Q * pderiv j G - pderiv j Q * pderiv i G := rfl
  have zero : δ G=0 := by
    simp only [δ,sub_apply,smul_apply,smul_eq_mul]
    ring
  let D : Derivation k B B := ((Algebra.linearMap (Poly k n) B).compDer δ).extendOfIsLocalization P.primeCompl
  have extD (f : Poly k n) : D (φ f) = φ (δ f) := Derivation.extendOfIsLocalization_algebraMap ..
  have independent := cotangent_pair_independent q g D
    (by change D (φ Q) ∉ m; rw [extD,eQ]; exact fun h ↦ minor ((IsLocalization.AtPrime.to_map_mem_maximal_iff B P _).mp h))
    (by change D (φ G)=0; rw [extD,zero,map_zero])
    (ε.algebraMap_notMem_maximalIdeal_sq (eG ▸ minor))
  have dimension := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp (inferInstance : IsRegularLocalRing B)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P B] at dimension
  have cap : finrank (ResidueField B) (CotangentSpace B) ≤ 2 := by
    exact_mod_cast (dimension.trans_le (WithBot.coe_le_coe.mpr height))
  have rank := independent.fintype_card_le_finrank
  have spans := independent.span_eq_top_of_card_eq_finrank'
    (le_antisymm rank (by simpa only [Fintype.card_fin] using cap))
  rw [Matrix.range_cons_cons_empty] at spans
  have gens : Submodule.span B ({q,g} : Set m) = ⊤ := by
    apply CotangentSpace.span_image_eq_top_iff.mp
    simpa only [Set.image_insert_eq,Set.image_singleton,toCotangentSpace_apply] using spans
  have lifted := congrArg (Submodule.map m.subtype) gens
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,Set.image_insert_eq,Set.image_singleton] at lifted
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,Localization.AtPrime.map_eq_maximalIdeal]
  exact lifted

/-- At a minimal component Krull's height theorem supplies the
height bound. A single denominator clears each prescribed element of
the component ideal into the actual pair of equations. -/
theorem jacobianPair_clearDenominator (P : Ideal (Poly k n)) (minimal : P ∈ (Ideal.span {Q,G}).minimalPrimes)
    {i j : Fin n} (minor : pderiv i Q * pderiv j G - pderiv j Q * pderiv i G ∉ P)
    {x : Poly k n} (hx : x ∈ P) : ∃ s ∉ P, s * x ∈ Ideal.span {Q,G} := by
  let _ : P.IsPrime := minimal.isPrime
  have height := Ideal.height_le_encard_of_mem_minimalPrimes_span minimal
  have two : ({Q,G} : Set (Poly k n)).encard ≤ 2 := by
    simpa only [Set.encard_singleton,one_add_one_eq_two] using Set.encard_insert_le {G} Q
  have eq := jacobianPair_localizes_to_prime P
    (minimal.le (Ideal.subset_span (Set.mem_insert ..)))
    (minimal.le (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) (height.trans two) minor
  have mem := Ideal.mem_map_of_mem (algebraMap _ (Localization.AtPrime P)) hx
  rw [← eq] at mem
  exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P) _ x).mp mem

/-- The projected complete intersection is reduced at the generic
point of every one of its components. -/
theorem SpanningCubicProjection.componentClearDenominator {k : Type} [Field k]
    {F : Poly k (n+1)} {S : Set (Vec k (n+1))}
    {p : Vec k (n+1)} (P : SpanningCubicProjection F S p) (J : Ideal (Poly k n))
    (minimal : J ∈ (Ideal.span {P.quadric,P.residual}).minimalPrimes) {x : Poly k n} (hx : x ∈ J) :
    ∃ s ∉ J, s * x ∈ Ideal.span {P.quadric,P.residual} := by
  obtain ⟨_,i,j,_,_,minor⟩ := P.component_minor J minimal
  exact jacobianPair_clearDenominator J minimal minor hx

end DimensionGrowth
