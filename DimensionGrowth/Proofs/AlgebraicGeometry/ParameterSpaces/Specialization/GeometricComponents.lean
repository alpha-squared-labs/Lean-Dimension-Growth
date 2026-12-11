/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The reduction to finite étale subextensions uses the argument of the Tau Ceti
contributors in RingTheory/TensorProduct/Reduced (2026, Apache 2.0).
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDegree
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
public import DimensionGrowth.Statements.Reductions
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-! Geometric components and rational points in the descent step of the height and projection reductions. -/

public noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth

attribute [local instance] MvPolynomial.algebraMvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem reduced_separable_tensor {K E A : Type*} [Field K] [Field E] [CommRing A]
    [Algebra K E] [Algebra.IsSeparable K E] [Algebra K A] [IsReduced A] :
    IsReduced (E ⊗[K] A) := by
  have : IsReduced (A ⊗[K] E) := by
    apply IsReduced.tensorProduct_of_flat_of_forall_fg
    intro B hB
    let : Field B := (Subalgebra.isField_of_algebraic B).toField
    have : Algebra.FiniteType K B := ⟨B.fg_top.mpr hB⟩
    have : Algebra.IsSeparable K B := Algebra.IsSeparable.of_algHom (E' := E) (f := B.val)
    have : Algebra.FormallyEtale K B := Algebra.FormallyEtale.of_isSeparable K B
    have : Algebra.Etale K B := ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    exact TauCeti.isReduced_of_smooth A (A ⊗[K] B)
  let e := Algebra.TensorProduct.comm K E A
  exact isReduced_of_injective e e.injective

/-- Extending the coefficient field of the embedded coordinate ring is the
same as extending scalars on its quotient. -/
def coneQuotientBaseChange {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} (I : Ideal (Poly K n)) :
    E ⊗[K] (Poly K n ⧸ I) ≃+* Poly E n ⧸ I.map (MvPolynomial.map (algebraMap K E)) := by
  let R := Poly K n
  let e := algebraTensorAlgEquiv (σ := Fin n) K E
  let j := Algebra.TensorProduct.includeRight (R := K) (A := E) (B := R)
  let φ := MvPolynomial.map (σ := Fin n) (algebraMap K E)
  have map_eq : I.map φ = (I.map j.toRingHom).map e.toRingEquiv.toRingHom := by
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro p
    change φ p = e (1 ⊗ₜ[K] p)
    simp [e, φ]
  exact (Algebra.TensorProduct.tensorQuotientEquiv (R := K) E R E I).toRingEquiv.trans
    (Ideal.quotientEquiv _ _ e.toRingEquiv map_eq)

/-- Extending a radical polynomial ideal along a separable algebraic
field extension preserves reducedness in the original polynomial ring. -/
theorem radical_map_separable {K E : Type*} [Field K] [Field E] [Algebra K E]
    [Algebra.IsSeparable K E] {n : ℕ} (I : Ideal (Poly K n)) (hi : I.IsRadical) :
    (I.map (MvPolynomial.map (algebraMap K E))).IsRadical := by
  have : IsReduced (Poly K n ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).mp hi
  let eqv := coneQuotientBaseChange (E := E) I
  have := reduced_separable_tensor (K := K) (E := E) (A := Poly K n ⧸ I)
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr (isReduced_of_injective eqv.symm eqv.symm.injective)

/-- Every minimal prime after extension of the coefficient field contracts
to the original prime, by flat going down. -/
theorem geometricComponent_contracts {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (I : Ideal (Poly K n)) [I.IsPrime] (P : Ideal (Poly E n))
    (hp : P ∈ (I.map (MvPolynomial.map (algebraMap K E))).minimalPrimes) :
    P.comap (MvPolynomial.map (algebraMap K E)) = I := by
  let R := Poly K n
  let S := Poly E n
  let e := Algebra.IsPushout.equiv K R E S
  have : Module.Flat R S := Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  have : P.IsPrime := hp.isPrime
  have hle : I ≤ P.under R := Ideal.map_le_iff_le_comap.mp hp.le
  obtain ⟨Q,hQP,hQ,hIQ⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := I) (q := P.under R) P hle
  have below : I.map (algebraMap R S) ≤ Q := Ideal.map_le_iff_le_comap.mpr hIQ.over.le
  have eq := (hp.2 ⟨hQ,below⟩ hQP).antisymm hQP
  exact eq ▸ hIQ.over.symm

/-- Going up from a geometric component to a rational point lands above its
evaluation ideal. The coordinate equations force the point upstairs uniquely. -/
theorem rationalPoint_mem_geometricComponent {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (Poly K n)) [I.IsPrime] (P : Ideal (Poly (Alg K) n))
    (hp : P ∈ (I.map (MvPolynomial.map (algebraMap K (Alg K)))).minimalPrimes)
    {x : Vec K n} (hx : x ∈ zeroLocus K I) :
    extendVec (algebraMap K (Alg K)) x ∈ zeroLocus (Alg K) P := by
  let R := Poly K n
  let S := Poly (Alg K) n
  let m := vanishingIdeal K {x}
  have : P.IsPrime := hp.isPrime
  have hle : P.under R ≤ m := (geometricComponent_contracts I P hp).le.trans
    (fun g hg ↦ (mem_vanishingIdeal_singleton_iff x g).mpr (hx g hg))
  obtain ⟨Q,hPQ,hQ,hm⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime m P hle
  obtain ⟨M,hM,hQM⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  obtain ⟨z,hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal (Alg K) hM
  have coords (i : Fin n) : z i = algebraMap K (Alg K) (x i) := by
    let g : R := X i - C (x i)
    have hg : g ∈ m := (mem_vanishingIdeal_singleton_iff x g).mpr (by simp [g])
    have under : g ∈ Q.under R := hm.symm ▸ hg
    have van := hQM (show algebraMap R S g ∈ Q from under)
    rw [hz, mem_vanishingIdeal_singleton_iff] at van
    change aeval z (map (algebraMap K (Alg K)) (X i - C (x i))) = 0 at van
    simpa [sub_eq_zero] using van
  have eq : z = extendVec (algebraMap K (Alg K)) x := funext coords
  subst z
  intro g hg
  exact (mem_vanishingIdeal_singleton_iff _ g).mp (hz ▸ hQM (hPQ hg))

/-- Every geometric component has the Krull dimension of the input
coordinate ring. This only uses integrality of the coefficient extension. -/
theorem geometricComponent_dimension {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (Poly K n)) [I.IsPrime] (P : Ideal (Poly (Alg K) n))
    (hp : P ∈ (I.map (MvPolynomial.map (algebraMap K (Alg K)))).minimalPrimes) :
    affineDim (zeroLocus (Alg K) P) = ringKrullDim (Poly K n ⧸ I) := by
  let R := Poly K n
  let S := Poly (Alg K) n
  have : P.IsPrime := hp.isPrime
  have under : P.under R = I := geometricComponent_contracts I P hp
  rw [affineDim, IsPrime.vanishingIdeal_zeroLocus, ← under]
  let : FaithfulSMul (R ⧸ P.under R) (S ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Ideal.algebraMap_quotient_injective
  exact dimension_eq_of_integral_extension

/-- The geometric component is a projective prime of the original dimension;
its individual embedded degree is bounded by the input degree. -/
theorem geometricComponent_degree {K : Type*} [Field K] {n d δ : ℕ}
    (I : Ideal (Poly K n)) (hI : IsProjectiveIdeal I) (degree : DimDegree I d δ)
    (P : Ideal (Poly (Alg K) n))
    (hp : P ∈ (I.map (MvPolynomial.map (algebraMap K (Alg K)))).minimalPrimes) :
    IsProjectiveIdeal P ∧ ∃ e ≤ δ, 0 < e ∧ DimDegree P d e := by
  let : I.IsPrime := hI.2.1
  let : P.IsPrime := hp.isPrime
  let φ := algebraMap K (Alg K)
  have hom := homogeneous_minimal_prime (homogeneousIdeal_map_coefficients φ I hI.1) hp
  obtain ⟨i,hi⟩ := hI.2.2
  have projective : IsProjectiveIdeal P := ⟨fun _ hg t ↦ homogeneousComponent_mem_of_mem hom hg t,
    hp.isPrime,i,fun h ↦ hi ((geometricComponent_contracts I P hp).le
      (show X i ∈ P.comap (map φ) by change map φ (X i) ∈ P; rwa [map_X]))⟩
  obtain ⟨d',e,he,deg⟩ := projectiveIdeal_has_dimDegree P projective
  have hdim := geometricComponent_dimension I P hp
  rw [affineDim, IsPrime.vanishingIdeal_zeroLocus, coneDimension_of_dimDegree P projective deg,
    coneDimension_of_dimDegree I hI degree] at hdim
  have dim : d'+1 = d+1 := by exact_mod_cast hdim
  obtain rfl : d' = d := Nat.succ.inj dim
  exact ⟨projective,e,degree_le_of_ideal_le hp.le ((dimDegree_map_coefficients φ I hI.1).mpr degree) deg,he,deg⟩

/-- In characteristic zero, failure of geometric primality gives two
distinct minimal primes. A single minimal prime would equal the radical,
and the extended ideal is already radical. -/
theorem distinct_geometric_minimalPrimes {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (I : Ideal (Poly K n)) [hI : I.IsPrime] (hn : ¬primeGeometric I) :
    let J := I.map (MvPolynomial.map (algebraMap K (Alg K)))
    ∃ P ∈ J.minimalPrimes, ∃ Q ∈ J.minimalPrimes, P ≠ Q := by
  let R := Poly K n
  let S := Poly (Alg K) n
  let φ := map (σ := Fin n) (algebraMap K (Alg K))
  let J := I.map φ
  have inj : Function.Injective φ := map_injective _ (algebraMap K (Alg K)).injective
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr inj
  obtain ⟨q,hq⟩ := Algebra.IsIntegral.comap_surjective R S (⟨I,hI⟩ : PrimeSpectrum R)
  have hle : J ≤ q.asIdeal := Ideal.map_le_iff_le_comap.mpr (congrArg PrimeSpectrum.asIdeal hq).ge
  obtain ⟨P,hP,-⟩ := Ideal.exists_minimalPrimes_le hle
  refine ⟨P,hP,?_⟩
  by_contra! h
  have single : J.minimalPrimes = {P} :=
    Set.Subset.antisymm (fun q hq ↦ (h q hq).symm) (Set.singleton_subset_iff.mpr hP)
  have rad : J.IsRadical := radical_map_separable I hI.isRadical
  have eq : J = P := by rw [← rad.radical, ← Ideal.sInf_minimalPrimes, single, sInf_singleton]
  apply hn
  change J.IsPrime
  exact eq.symm ▸ hP.isPrime

/-- Distinct geometric components of an integral model contain all rational
points in their intersection. Its dimension drops by at least one on the
affine cone, including when the only common point is the origin. -/
theorem geometricPair_intersection {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (Poly K n)) [I.IsPrime] {P Q : Ideal (Poly (Alg K) n)}
    (hP : P ∈ (I.map (map (algebraMap K (Alg K)))).minimalPrimes)
    (hQ : Q ∈ (I.map (map (algebraMap K (Alg K)))).minimalPrimes) (hne : P ≠ Q) :
    let D := ringKrullDim (Poly K n ⧸ I)
    let X := zeroLocus (Alg K) I
    let U := zeroLocus (Alg K) P
    let V := zeroLocus (Alg K) Q
    U ≠ V ∧
      (algebraicSet U ∧ (vanishingIdeal (Alg K) U).IsPrime ∧ U ⊆ X ∧ affineDim U = D) ∧
      (algebraicSet V ∧ (vanishingIdeal (Alg K) V).IsPrime ∧ V ⊆ X ∧ affineDim V = D) ∧
      (∀ x ∈ zeroLocus K I, extendVec (algebraMap K (Alg K)) x ∈ U ∩ V) ∧
      affineDim (U ∩ V) + 1 ≤ D := by
  let E := Alg K
  let J := I.map (map (σ := Fin n) (algebraMap K E))
  let U := zeroLocus E P
  let V := zeroLocus E Q
  have facts (p : Ideal (Poly E n)) (hp : p ∈ J.minimalPrimes) :
      algebraicSet (zeroLocus E p) ∧ (vanishingIdeal E (zeroLocus E p)).IsPrime ∧
      zeroLocus E p ⊆ zeroLocus E I ∧ affineDim (zeroLocus E p) = ringKrullDim (Poly K n ⧸ I) := by
    let : p.IsPrime := hp.isPrime
    refine ⟨by rw [algebraicSet, IsPrime.vanishingIdeal_zeroLocus],
      by rwa [IsPrime.vanishingIdeal_zeroLocus], ?_, geometricComponent_dimension I p hp⟩
    intro x hx g hg
    have h := hx _ (hp.le (Ideal.mem_map_of_mem _ hg))
    change eval x (map (algebraMap K E) g) = 0 at h
    simpa only [eval_map, aeval_def] using h
  let : P.IsPrime := hP.isPrime
  let : Q.IsPrime := hQ.isPrime
  have distinct : U ≠ V := fun he ↦ hne (by
    simpa only [U,V,IsPrime.vanishingIdeal_zeroLocus] using congrArg (vanishingIdeal E) he)
  refine ⟨distinct, facts P hP, facts Q hQ,
    fun x hx ↦ ⟨rationalPoint_mem_geometricComponent I P hP hx,
      rationalPoint_mem_geometricComponent I Q hQ hx⟩, ?_⟩
  have incomparable : ¬ Q ≤ P := fun h ↦ hne ((hP.2 hQ.1 h).antisymm h)
  obtain ⟨g,hgQ,hgP⟩ := Set.not_subset.mp incomparable
  let T := vanishingIdeal E (U ∩ V)
  have pt : P ≤ T := fun f hf x hx ↦ hx.1 f hf
  have gt : g ∈ T := fun x hx ↦ hx.2 g hgQ
  have nd : Ideal.Quotient.mk P g ≠ 0 := fun hz ↦ hgP (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have bound := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor pt)
    (Ideal.Quotient.factor_surjective _) (mem_nonZeroDivisors_of_ne_zero nd)
    (show Ideal.Quotient.factor pt (Ideal.Quotient.mk P g) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr gt)
  have dim := geometricComponent_dimension I P hP
  rw [affineDim, IsPrime.vanishingIdeal_zeroLocus] at dim
  exact bound.trans_eq dim

theorem geometricComponent_intersection {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (I : Ideal (Poly K n)) [I.IsPrime] (hn : ¬primeGeometric I) :
    let D := ringKrullDim (Poly K n ⧸ I)
    let X := zeroLocus (Alg K) I
    ∃ U V : Set (Vec (Alg K) n), U ≠ V ∧
      (algebraicSet U ∧ (vanishingIdeal (Alg K) U).IsPrime ∧ U ⊆ X ∧ affineDim U = D) ∧
      (algebraicSet V ∧ (vanishingIdeal (Alg K) V).IsPrime ∧ V ⊆ X ∧ affineDim V = D) ∧
      (∀ x ∈ zeroLocus K I, extendVec (algebraMap K (Alg K)) x ∈ U ∩ V) ∧
      affineDim (U ∩ V) + 1 ≤ D := by
  obtain ⟨P,hP,Q,hQ,ne⟩ := distinct_geometric_minimalPrimes I hn
  exact ⟨_,_,geometricPair_intersection I hP hQ ne⟩

/-- The two top components and the dimension bound for conjugate intersections, with projective
dimension defined by the Hilbert polynomial. -/
theorem geometricPair_projective_geometry {K : Type*} [Field K] {n d δ : ℕ}
    (I : Ideal (Poly K n)) (hI : IsProjectiveIdeal I) (degree : DimDegree I d δ)
    {P Q : Ideal (Poly (Alg K) n)} (hp : P ∈ (I.map (map (algebraMap K (Alg K)))).minimalPrimes)
    (hq : Q ∈ (I.map (map (algebraMap K (Alg K)))).minimalPrimes) (hne : P ≠ Q) :
    let U := zeroLocus (Alg K) P
    let V := zeroLocus (Alg K) Q
    U ≠ V ∧ topComponent (zeroLocus (Alg K) I) U (d+1) ∧
      topComponent (zeroLocus (Alg K) I) V (d+1) ∧
      (∀ x ∈ zeroLocus K I, extendVec (algebraMap K (Alg K)) x ∈ U ∩ V) ∧ dimAtMost (U ∩ V) d := by
  have : I.IsPrime := hI.2.1
  let U := zeroLocus (Alg K) P
  let V := zeroLocus (Alg K) Q
  obtain ⟨ne,hU,hV,points,drop⟩ := geometricPair_intersection I hp hq hne
  have hd := coneDimension_of_dimDegree I hI degree
  rw [hd] at drop hU hV
  have closure := zeroLocus_vanishingIdeal_le (k := Alg K) (zeroLocus (Alg K) I)
  refine ⟨ne,⟨hU.1,hU.2.1,hU.2.2.2,hU.2.2.1.trans closure⟩,
    ⟨hV.1,hV.2.1,hV.2.2.2,hV.2.2.1.trans closure⟩,points,?_⟩
  rcases dimAtMost_of_affineDim_le (U ∩ V) ((le_add_of_nonneg_right zero_le_one).trans drop) with
    he | ⟨e,hdim,_⟩
  · exact Or.inl he
  · rw [hdim] at drop
    have le : e+1 ≤ d+1 := by exact_mod_cast drop
    exact Or.inr ⟨e,hdim,by omega⟩

theorem conjugateIntersection_geometry {K : Type*} [Field K] [CharZero K] {n d δ : ℕ}
    (I : Ideal (Poly K n)) (hI : IsProjectiveIdeal I) (degree : DimDegree I d δ)
    (hn : ¬primeGeometric I) :
    ∃ U V : Set (Vec (Alg K) n), U ≠ V ∧ topComponent (zeroLocus (Alg K) I) U (d+1) ∧
      topComponent (zeroLocus (Alg K) I) V (d+1) ∧
      (∀ x ∈ zeroLocus K I, extendVec (algebraMap K (Alg K)) x ∈ U ∩ V) ∧ dimAtMost (U ∩ V) d := by
  let : I.IsPrime := hI.2.1
  obtain ⟨P,hP,Q,hQ,ne⟩ := distinct_geometric_minimalPrimes I hn
  exact ⟨_,_,geometricPair_projective_geometry I hI degree hP hQ ne⟩

end DimensionGrowth
