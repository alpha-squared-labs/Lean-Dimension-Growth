/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GaussFlatLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.LinearSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.RingTheory.Nullstellensatz

/-! Tangent hyperplanes of smooth flat points on an integral cubic in
characteristic zero. On every component of the flat tests the gradient
ratios are constants in the function field. The polynomial identities
obtained by clearing the chosen derivative specialize at every point. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped nonZeroDivisors
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {m : ℕ}

theorem flatCubic_gradientOnComponent {F : Poly k m} (hom : F.IsHomogeneous 3)
    (P : Ideal (Poly k m)) [P.IsPrime] (j : Fin m) (onF : F ∈ P)
    (tests : ∀ u, tangentPolarTest F j (quadraticGridPoint u) ∈ P) :
    ∃ a : Vec k m, a j = 1 ∧ ∀ x ∈ zeroLocus k P, gradientAt F x j ≠ 0 →
      gradientAt F x = gradientAt F x j • a := by
  classical
  by_cases zero : pderiv j F ∈ P
  · exact ⟨Pi.single j 1,Pi.single_eq_same ..,fun x hx hj ↦ (hj (hx _ zero)).elim⟩
  let R := Poly k m ⧸ P
  let E := FractionRing R
  let : Algebra.EssFiniteType R E := Algebra.EssFiniteType.of_isLocalization E R⁰
  let : Algebra.EssFiniteType k E := Algebra.EssFiniteType.comp k R E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let q := (IsScalarTower.toAlgHom k R E).comp (Ideal.Quotient.mkₐ k P)
  let x (i : Fin m) := q (X i)
  have ae : aeval x = q := by ext i; simp [x]
  have ker (H : Poly k m) : aeval x H = 0 ↔ H ∈ P := by
    rw [ae]
    change algebraMap R E (Ideal.Quotient.mk P H) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective R E),Ideal.Quotient.eq_zero_iff_mem]
  have hj : aeval x (pderiv j F) ≠ 0 := fun h ↦ zero ((ker _).mp h)
  let G := map (algebraMap k E) F
  have gj : gradientAt G x j ≠ 0 := by simpa only [G,gradientAt_map] using hj
  have flat (v) (hv : dot v (gradientAt G x) = 0) : eval v (polar G x) = 0 := by
    by_contra ne
    obtain ⟨u,hu⟩ := (tangentQuadric_tests _ j gj (cubicPolar_homogeneous (hom.map _) x)).mp ⟨v,hv,ne⟩
    exact hu ((tangentPolarTest_baseChange F j u x).symm.trans ((ker _).mpr (tests u)))
  choose a ratio using gaussRatios_constant_of_flat hom x ((ker _).mpr onF) j hj flat
  have eq (i) : pderiv i F - C (a i)*pderiv j F ∈ P := (ker _).mp (by
    rw [map_sub,map_mul,aeval_C,ratio,div_mul_cancel₀ _ hj,sub_self])
  refine ⟨a,(algebraMap k E).injective (by rw [ratio,div_self hj,map_one]),?_⟩
  intro v hv _
  funext i
  have cleared : eval v (pderiv i F - C (a i)*pderiv j F) = 0 := hv _ (eq i)
  rw [map_sub,map_mul,eval_C,sub_eq_zero] at cleared
  exact cleared.trans (mul_comm ..)

private theorem flatCubic_pivotTangents {n : ℕ} {F : Poly k (n+2)} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (j : Fin (n+2)) :
    ∃ cuts : Finset (Module.Dual k (Vec k (n+2))), cuts.card ≤ 5^(Fintype.card (Fin (n+2) → Fin 3))*3 ∧
      (∀ l ∈ cuts, l ≠ 0) ∧ ∀ p : Vec k (n+2), p ≠ 0 → eval p F = 0 → gradientAt F p j ≠ 0 →
        (∀ v, dot v (gradientAt F p) = 0 → eval v (polar F p) = 0) →
        ∃ l ∈ cuts, ∀ v, dot v (gradientAt F p) = 0 ↔ l v = 0 := by
  classical
  let I := Ideal.span {F}
  let test (u : Fin (n+2) → Fin 3) := tangentPolarTest F j (quadraticGridPoint u)
  let forms := Finset.univ.toList.map test
  let J := I ⊔ Ideal.span {H | H ∈ forms}
  have initial := prime_degreeCover I (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree (d := n) hom irr.ne_zero (by decide)) (by decide)
  have listed (u) : test u ∈ forms := List.mem_map.mpr ⟨u,by simp,rfl⟩
  have degree (H) (h : H ∈ forms) : H.IsHomogeneous 5 := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact tangentPolarTest_homogeneous hom _ _
  obtain ⟨pieces,total,props,cover⟩ := initial.formSections forms degree (by decide)
  have length : pieces.length ≤ (pieces.map (fun t ↦ t.2.2)).sum := by
    have h := (pieces.map (fun t ↦ t.2.2)).length_nsmul_le_sum 1 (by
      intro a ha; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha; exact (props t ht).2.2.1)
    simpa using h
  let P (i : Fin pieces.length) := (pieces.get i).1
  have info (i : Fin pieces.length) := props _ (pieces.get_mem i)
  have component (i) : ∃ a : Vec k (n+2), a j = 1 ∧ ∀ x ∈ zeroLocus k (P i), gradientAt F x j ≠ 0 →
      gradientAt F x = gradientAt F x j • a := by
    let : (P i).IsPrime := (info i).2.1.2.1
    apply flatCubic_gradientOnComponent hom
    · exact (info i).1 ((le_sup_left : I ≤ J) (Ideal.mem_span_singleton_self F))
    · exact fun u ↦ (info i).1 ((le_sup_right : Ideal.span {H | H ∈ forms} ≤ J) (Ideal.subset_span (listed u)))
  choose a pivot specializes using component
  let normal (i : Fin pieces.length) := dotProductEquiv k _ (a i)
  refine ⟨Finset.univ.image normal,Finset.card_image_le.trans ?_,?_,?_⟩
  · simpa only [Finset.card_univ,Fintype.card_fin,forms,List.length_map,Finset.length_toList] using length.trans total
  · intro l hl
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    exact (dotProductEquiv k _).map_ne_zero_iff.mpr fun z ↦ one_ne_zero ((pivot i).symm.trans (congrFun z j))
  intro p np onF smooth flat
  have onJ : p ∈ zeroLocus k J := by
    change p ∈ zeroLocus k (Ideal.span {F} ⊔ Ideal.span {H | H ∈ forms})
    rw [← Ideal.span_union,zeroLocus_span]
    refine Set.forall_mem_union.mpr ⟨Set.forall_mem_singleton.mpr onF,?_⟩
    intro H hH
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hH
    exact (tangentPolarTest_value ..).trans (flat _ (tangentDirection_orthogonal ..))
  obtain ⟨t,ht,pt⟩ := (cover p np).mp onJ
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
  refine ⟨normal i,Finset.mem_image_of_mem _ (Finset.mem_univ _),fun v ↦ ?_⟩
  change v ⬝ᵥ gradientAt F p = 0 ↔ a i ⬝ᵥ v = 0
  rw [specializes i p pt smooth,dotProduct_smul,smul_eq_mul,mul_eq_zero,or_iff_right smooth,dotProduct_comm]

/-- The number of tangent hyperplanes at all smooth flat points is bounded
solely in terms of the ambient dimension, in every algebraically closed field
of characteristic zero. Points in the cuts are measured in original coordinates. -/
theorem flatCubic_tangentHyperplanes (n : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k (n+2)),
      F.IsHomogeneous 3 → Irreducible F → ∃ cuts : Finset (Module.Dual k (Vec k (n+2))),
        cuts.card ≤ D ∧ (∀ l ∈ cuts, l ≠ 0) ∧ ∀ p : Vec k (n+2), p ≠ 0 → eval p F = 0 → gradientAt F p ≠ 0 →
          (∀ v, dot v (gradientAt F p) = 0 → eval v (polar F p) = 0) →
          ∃ l ∈ cuts, ∀ v, dot v (gradientAt F p) = 0 ↔ l v = 0 := by
  classical
  let d := 5^(Fintype.card (Fin (n+2) → Fin 3))*3
  refine ⟨(n+2)*d,?_⟩
  intro k _ _ _ F hom irr
  choose cuts size nz hits using flatCubic_pivotTangents hom irr
  refine ⟨Finset.univ.biUnion cuts,Finset.card_biUnion_le.trans ?_,?_,?_⟩
  · exact (Finset.sum_le_sum (fun j _ ↦ size j)).trans_eq (by simp [d])
  · rintro l hl
    obtain ⟨j,_,mem⟩ := Finset.mem_biUnion.mp hl
    exact nz j l mem
  · intro p np onF smooth flat
    obtain ⟨j,hj⟩ := Function.ne_iff.mp smooth
    obtain ⟨l,hl,eq⟩ := hits j p np onF hj flat
    exact ⟨l,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hl⟩,eq⟩

end DimensionGrowth
