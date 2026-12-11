/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.SpecialFibreProjection
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.BoundarySeparation

/-! A single bounded centre for the generic and special fibres, separation
of the geometric boundary, and simultaneous retention of the heights of
the rational directions at infinity. The grid is fixed before the space
curve and the prime of the number field. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

theorem ordinarySpaceCurve_projection (K : Type) [Field K] [NumberField K] (e : ℕ) (pos : 0 < e)
    (τ : ℝ) (hτ : 0 < τ) (lt : τ ≤ 1) :
    ∃ (m : ℕ) (C : ℝ), 0 < m ∧ 1 ≤ C ∧
      let T : Finset ℤ := (Finset.range m).map Nat.castEmbedding
      ∀ (I : Ideal (Poly K 4)), IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 e → X 0 ∉ I →
      ∀ (k : Type) [Field k] (red : Integers K →+* k), Function.Surjective red → m ≤ ringChar k → ∀ slope : k,
      ∃ u ∈ T ×ˢ T,
        let A := boundaryCentreMatrix u
        let J := integralClosureEquations I red
        let geometricBoundary := spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))
        (u.2:k) ≠ slope ∧ Module.Finite (projectionAlgebra J (projectionForms A)) (Poly k 4 ⧸ J) ∧
        Module.Finite (projectionAlgebra I (projectionForms A)) (Poly K 4 ⧸ I) ∧
        (∃ G : Poly K 3, RingHom.ker (projectionMap I A) = Ideal.span {G} ∧ geoForm e G ∧
          projectionGeometry I A G) ∧
        (∀ p ∈ geometricBoundary, ∀ q ∈ geometricBoundary, p ≠ q →
          (projectedBoundaryPair u p.rep) 0*(projectedBoundaryPair u q.rep) 1 ≠
          (projectedBoundaryPair u p.rep) 1*(projectedBoundaryPair u q.rep) 0) ∧
        ∀ p ∈ spaceCurveBoundary I, projectedBoundaryPair u p.rep ≠ 0 ∧
          Height.mulHeight p.rep^(1-τ) ≤ C*Height.mulHeight (projectedBoundaryPair u p.rep) := by
  obtain ⟨m,C,hm,hC,choose⟩ := simultaneousBoundaryProjection K e (e+e+e^2+1) τ hτ lt
  refine ⟨m,C,hm,hC,?_⟩
  intro T I hi geom degree affine k _ red sur char slope
  have side : T.card = m := by simp [T]
  let : CharP (Alg k) (ringChar k) := (Algebra.charP_iff k (Alg k) _).mp (ringChar.charP k)
  have distinct : Set.InjOn (fun i : ℤ ↦ (i:Alg k)) T := by
    intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    have hij : (i:Alg k) = (j:Alg k) := by simpa using eq
    exact congrArg _ (CharP.natCast_injOn_Iio (Alg k) (ringChar k)
      ((Finset.mem_range.mp hi).trans_le char) ((Finset.mem_range.mp hj).trans_le char) hij)
  obtain ⟨badG,gSize,generic⟩ := spaceCurve_birationalExceptions I hi geom degree pos (Equiv.refl _) affine T
  let : (RingHom.ker red).IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  obtain ⟨badS,sSize,special⟩ := specialFibre_projectionExceptions I hi geom degree pos red sur (NeZero.ne _) T distinct
  let J := I.map (MvPolynomial.map (algebraMap K (Alg K)))
  let : I.IsPrime := hi.2.1
  let : J.IsPrime := geom
  have minimal : J ∈ J.minimalPrimes := by simp [Ideal.minimalPrimes_eq_subsingleton_self]
  have affineJ : X 0 ∉ J := fun h ↦ affine ((geometricComponent_contracts I J minimal).le
    (show X 0 ∈ J.comap (MvPolynomial.map (algebraMap K (Alg K))) by
      change MvPolynomial.map _ (X 0) ∈ J; rwa [map_X]))
  obtain ⟨finJ,cardJ⟩ := spaceCurveBoundary_card J (projectiveIdeal_geometric_extension I hi geom)
    ((dimDegree_map_coefficients _ I hi.1).mpr degree) affineJ
  obtain ⟨badB,bSize,separate⟩ := boundarySeparation_gridExceptions finJ.toFinset T Int.cast_injective.injOn
  have sizeJ : finJ.toFinset.card ≤ e := (Set.ncard_eq_toFinset_card _ finJ) ▸ cardJ
  have cardB := bSize.trans (Nat.mul_le_mul_right T.card (Nat.pow_le_pow_left sizeJ 2))
  obtain ⟨finK,cardK⟩ := spaceCurveBoundary_card I hi degree affine
  let Z := finK.toFinset.image Projectivization.rep
  have sizeZ : Z.card ≤ e := Finset.card_image_le.trans ((Set.ncard_eq_toFinset_card _ finK) ▸ cardK)
  let rows := T.filter (fun j : ℤ ↦ (j:k) = slope)
  have oneRow : rows.card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha b hb
    obtain ⟨ha,eq⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,eq'⟩ := Finset.mem_filter.mp hb
    exact distinct ha hb (by simpa using congrArg (algebraMap k (Alg k)) (eq.trans eq'.symm)))
  let bad := ((badG ∪ badS) ∪ badB) ∪ (T ×ˢ rows)
  have rowCost : (T ×ˢ rows).card ≤ T.card := by
    rw [Finset.card_product]; simpa using Nat.mul_le_mul_left T.card oneRow
  have total : bad.card ≤ (e+e+e^2+1)*m := calc
    _ ≤ ((badG.card+badS.card)+badB.card)+(T ×ˢ rows).card := (Finset.card_union_le ..).trans
      (Nat.add_le_add_right ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _)) _)
    _ ≤ (e*T.card+e*T.card)+e^2*T.card+T.card := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add gSize sSize) cardB) rowCost
    _ = _ := by rw [side]; ring
  obtain ⟨u,hu,good,retain⟩ := choose Z sizeZ (fun z hz ↦ by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz; exact p.rep_ne_zero) bad total
  have ok : u ∉ (badG ∪ badS) ∪ badB := fun h ↦ good (Finset.mem_union_left _ h)
  have ng : u ∉ badG := fun h ↦ ok (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have ns : u ∉ badS := fun h ↦ ok (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have nb : u ∉ badB := fun h ↦ ok (Finset.mem_union_right _ h)
  have row : (u.2:k) ≠ slope := fun eq ↦ good (Finset.mem_union_right _ (Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp hu).1,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hu).2,eq⟩⟩))
  obtain ⟨finite,image⟩ := generic u hu ng
  refine ⟨u,hu,row,special u hu ns,finite,image,fun p hp q hq ↦ separate u hu nb p
    (finJ.mem_toFinset.mpr hp) q (finJ.mem_toFinset.mpr hq),fun p hp ↦ ?_⟩
  exact retain p.rep (Finset.mem_image_of_mem _ (finK.mem_toFinset.mpr hp))

end DimensionGrowth
