/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedBoundaryHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.FlatBoundary

/-! Transport the boundary-depth theorem for the flat curve to a linear
projection. A single row nonzero at the common reduced point supplies
a unit denominator at every geometric boundary point. -/

public noncomputable section
open NumberField Polynomial IsLocalRing Matrix
open scoped Classical
namespace DimensionGrowth

theorem extendedPrime_localPower {K E : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] (P : Ideal (Integers K)) [P.IsPrime] (nP : P ≠ ⊥)
    (Q : Ideal (Integers E)) [Q.IsPrime] [Q.LiesOver P] (nQ : Q ≠ ⊥) :
    let j := algebraMap (Integers K) (Integers E)
    let S := Localization.AtPrime Q
    let d := algebraMap (Integers E) S
    ∃ r : ℕ, 1 ≤ r ∧ (P.map j).map d = (maximalIdeal S)^r ∧ ∀ t ∈ P, j t ∈ Q^r := by
  intro j S d
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Integers E) nQ S
  let : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance nQ
  have nJ : (P.map j).map d ≠ ⊥ := by
    rw [Ne,Ideal.map_eq_bot_iff_of_injective (IsLocalization.injective S Q.primeCompl_le_nonZeroDivisors),
      Ideal.map_eq_bot_iff_of_injective (RingOfIntegers.algebraMap.injective K E)]
    exact nP
  have leQ : P.map j ≤ Q := Ideal.map_le_iff_le_comap.mpr (Ideal.LiesOver.over (P := Q) (p := P)).le
  have proper : (P.map j).map d ≤ maximalIdeal S := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q S]
    exact Ideal.map_mono leQ
  obtain ⟨π,irr⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨r,order⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible nJ irr
  rw [← Ideal.span_singleton_pow,← irr.maximalIdeal_eq] at order
  have nr : r ≠ 0 := fun z ↦ (maximalIdeal.isMaximal S).ne_top
    (top_unique (by simpa [order,z] using proper))
  refine ⟨r,Nat.one_le_iff_ne_zero.mpr nr,order,fun t ht ↦ ?_⟩
  rw [← IsLocalization.AtPrime.under_maximalIdeal_pow Q S]
  change d (j t) ∈ (maximalIdeal S)^r
  rw [← order]
  exact Ideal.mem_map_of_mem d (Ideal.mem_map_of_mem j ht)

theorem geometricCone_smul {K E : Type} [Field K] [Field E] [Algebra K E] {n : ℕ}
    {I : Ideal (Poly K n)} (hom : IsProjectiveIdeal I) {w : Vec E n}
    (point : w ∈ MvPolynomial.zeroLocus E I) (a : E) : a • w ∈ MvPolynomial.zeroLocus E I := by
  intro g hg
  have part (t : ℕ) : MvPolynomial.aeval (a • w) (MvPolynomial.homogeneousComponent t g) = 0 := by
    have val := point _ (hom.1 g hg t)
    rw [MvPolynomial.aeval_def,← MvPolynomial.eval_map] at val ⊢
    rw [((MvPolynomial.homogeneousComponent_mem t g).map _).eval_smul,val,mul_zero]
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent g]
  simp only [map_sum,part,Finset.sum_const_zero]

/-- The rational map on the generic boundary may have many preimages.
For the local discriminant it suffices that every affine root has one
geometric preimage in the chosen field and that the denominator row
misses the common reduced point [0:0:1]. -/
theorem ordinaryProjection_boundaryChart {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : Integers K →+* k) (sur : Function.Surjective red) (ch : 5 < ringChar k)
    (π : Integers K) (zero : red π = 0) (simple : π ∉ (RingHom.ker red)^2)
    (q c : Poly (Integers K) 3) (hq : q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (ordinary : ∀ x : Vec (Alg k) 2, x ≠ 0 →
      MvPolynomial.eval (Fin.snoc x 0) (geometric (MvPolynomial.map red q)) ≠ 0 ∨
      MvPolynomial.eval (Fin.snoc x 0) (geometric (MvPolynomial.map red c)) ≠ 0)
    (I : Ideal (Poly K 4)) (hom : IsProjectiveIdeal I) (geom : primeGeometric I) {e : ℕ}
    (curve : DimDegree I 1 e) (small : e ≤ 4)
    (model : MvPolynomial.map (algebraMap (Integers K) K) (boundaryModel π q c) ∈ I)
    (infty : dimAtMost {w ∈ MvPolynomial.zeroLocus (Alg k) (integralClosureEquations I red) | w 0 = 0} 1)
    (p : K[X]) (E : Type) [Field E] [NumberField E] [Algebra K E] (Q : Ideal (Integers E))
    [Q.IsPrime] [Q.LiesOver (RingHom.ker red)] (nQ : Q ≠ ⊥) (split : (p.map (algebraMap K E)).Splits) :
    let S := Localization.AtPrime Q
    let ψ := Localization.mapToFractionRing E Q.primeCompl S Q.primeCompl_le_nonZeroDivisors
    ∀ (A : Matrix (Fin 2) (Fin 3) S), IsUnit (A 1 2) →
      (∀ x : E, (p.map (algebraMap K E)).IsRoot x → ∃ w : Vec E 4, w ≠ 0 ∧ w 0 = 0 ∧
        w ∈ MvPolynomial.zeroLocus E I ∧
        x*(A.map ψ *ᵥ (fun i ↦ w i.succ)) 1 = (A.map ψ *ᵥ (fun i ↦ w i.succ)) 0) →
      projectedBoundaryChart p (RingHom.ker red) := by
  intro S ψ A row lifts
  let P := RingHom.ker red
  let : P.IsPrime := RingHom.ker_isPrime red
  let j := algebraMap (Integers K) (Integers E)
  let d := algebraMap (Integers E) S
  let J := (P.map j).map d
  have np : P ≠ ⊥ := fun z ↦ (show π ≠ 0 from fun h ↦ simple (h ▸ Ideal.zero_mem _))
    (Ideal.mem_bot.mp (z ▸ (show π ∈ P from zero)))
  obtain ⟨r,hr,ideal,base⟩ := extendedPrime_localPower P np Q nQ
  have compat (s : Integers K) : (j s:E) = algebraMap K E (s:K) := by
    change algebraMap (Integers E) E (j s) = algebraMap K E (algebraMap (Integers K) K s)
    simp only [j,← IsScalarTower.algebraMap_apply]
  have under : Q.comap j = P := (Ideal.LiesOver.over (P := Q) (p := P)).symm
  refine ⟨E,inferInstance,inferInstance,inferInstance,Q,inferInstance,inferInstance,nQ,split,A,?_⟩
  intro x root
  obtain ⟨w,nw,w0,point,project⟩ := lifts x root
  obtain ⟨u,a,_,scale,primitive⟩ := primePrimitiveTuple w nw Q nQ
  have u0 : u 0 = 0 := RingOfIntegers.coe_injective (by
    change (u 0:E) = 0
    rw [scale,w0,mul_zero])
  have scaled : (fun i ↦ (u i:E)) = a • w := funext scale
  have depth := ordinaryBoundaryDepth K k red π q c I e sur ch zero simple hq hc ordinary hom geom curve small
    model infty E j compat Q u r inferInstance under hr (base π zero) u0 primitive
    (scaled ▸ geometricCone_smul hom point a)
  let z (i : Fin 3) := d (u i.succ)
  have localize {s : Integers E} (h : s^2 ∈ Q^r) : (d s)^2 ∈ J := by
    rw [show J = (maximalIdeal S)^r from ideal,← IsLocalization.AtPrime.map_eq_maximalIdeal Q S,
      ← Ideal.map_pow,← map_pow]
    exact Ideal.mem_map_of_mem d h
  have inQ {s : Integers E} (h : s^2 ∈ Q^r) : s ∈ Q :=
    Ideal.IsPrime.mem_of_pow_mem inferInstance 2
      (by simpa only [pow_one] using Ideal.pow_le_pow_right (I := Q) hr h)
  have third : u 3 ∉ Q := by
    intro bad
    obtain ⟨i,hi⟩ := primitive
    fin_cases i
    · exact hi (u0 ▸ Q.zero_mem)
    · exact hi (inQ depth.1)
    · exact hi (inQ depth.2)
    · exact hi bad
  let res := residue S
  have vanishes {s : Integers E} (h : s ∈ Q) : res (d s) = 0 :=
    (residue_eq_zero_iff _).mpr ((IsLocalization.AtPrime.to_map_mem_maximal_iff S Q s).mpr h)
  have unit : IsUnit ((A *ᵥ z) 1) := by
    apply notMem_maximalIdeal.mp
    rw [← residue_eq_zero_iff]
    have h0 : res (z 0) = 0 := vanishes (inQ depth.1)
    have h1 : res (z 1) = 0 := vanishes (inQ depth.2)
    have h2 : res (z 2) ≠ 0 := fun hz ↦ third ((IsLocalization.AtPrime.to_map_mem_maximal_iff S Q _).mp
      ((residue_eq_zero_iff _).mp hz))
    change res ((A *ᵥ z) 1) ≠ 0
    simpa only [mulVec,dotProduct,Fin.sum_univ_three,map_add,map_mul,h0,h1,mul_zero,zero_add] using
      (show res (A 1 2)*res (z 2) ≠ 0 from mul_ne_zero (row.map res).ne_zero h2)
  have coordinates : ψ ∘ z = a • (fun i : Fin 3 ↦ w i.succ) :=
    funext fun i ↦ (ψ.commutes _).trans (scale i.succ)
  have image (i : Fin 2) : ψ ((A *ᵥ z) i) = a*((A.map ψ *ᵥ (fun j ↦ w j.succ)) i) := by
    have eq := ψ.toRingHom.map_mulVec A z i
    change ψ ((A *ᵥ z) i) = (A.map ψ *ᵥ (ψ ∘ z)) i at eq
    rw [eq,coordinates,mulVec_smul]
    rfl
  refine ⟨z,localize depth.1,localize depth.2,unit,?_⟩
  change x*ψ ((A *ᵥ z) 1) = ψ ((A *ᵥ z) 0)
  rw [image,image]
  linear_combination a*project

end DimensionGrowth
