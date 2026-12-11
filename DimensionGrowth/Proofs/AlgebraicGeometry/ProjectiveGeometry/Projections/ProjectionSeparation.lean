/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionNormalization
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProduct
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Nullstellensatz

/-! Geometric base change and separation of a specified fibre. The
coefficient bound also applies when the specified point is the generic
point evaluated in an algebraic closure of its function field. -/

public noncomputable section
open MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth

/-- Over an algebraically closed ground field a prime cone stays integral
over every extension, including transcendental extensions. -/
theorem conePrime_map_algClosed {k E : Type*} [Field k] [IsAlgClosed k] [Field E]
    (φ : k →+* E) {n : ℕ} (I : Ideal (Poly k n)) [I.IsPrime] :
    (I.map (MvPolynomial.map φ)).IsPrime := by
  let : Algebra k E := φ.toAlgebra
  let R := Poly k n ⧸ I
  let : NoZeroDivisors (R ⊗[k] E) := finiteType_tensor_noZeroDivisors k R E
  let : Nontrivial (R ⊗[k] E) :=
    (Algebra.TensorProduct.includeLeft_injective (A := R) (S := k) (algebraMap k E).injective).nontrivial
  let : IsDomain (R ⊗[k] E) := NoZeroDivisors.to_isDomain (R ⊗[k] E)
  let e := (Algebra.TensorProduct.comm k R E).toRingEquiv.trans (coneQuotientBaseChange (E := E) I)
  exact (Ideal.Quotient.isDomain_iff_prime _).mp (e.symm.toMulEquiv.isDomain _)

/-- The original geometric primality test over the algebraic closure of
the coefficient field suffices in every algebraically closed overfield. -/
theorem projectiveIdeal_geometric_extension {K E : Type*} [Field K] [Field E] [IsAlgClosed E]
    [Algebra K E] {n : ℕ} (I : Ideal (Poly K n)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I) :
    IsProjectiveIdeal (I.map (MvPolynomial.map (algebraMap K E))) := by
  let : I.IsPrime := hi.2.1
  let ι := algebraMap K E
  let J := I.map (MvPolynomial.map ι)
  let k := Alg K
  let P := I.map (MvPolynomial.map (algebraMap K k))
  let : P.IsPrime := geom
  let φ : k →ₐ[K] E := IsAlgClosed.lift
  have eq : P.map (MvPolynomial.map φ.toRingHom) = J := by
    rw [show P = I.map (MvPolynomial.map (algebraMap K k)) from rfl,Ideal.map_map]
    apply congrArg (fun f ↦ I.map f)
    exact RingHom.ext fun f ↦ (MvPolynomial.map_map _ _ f).trans
      (congrArg (fun v : K →+* E ↦ MvPolynomial.map v f) (RingHom.ext φ.commutes))
  have prime : J.IsPrime := eq ▸ conePrime_map_algClosed φ.toRingHom P
  let : J.IsPrime := prime
  have min : J ∈ J.minimalPrimes := by simp [Ideal.minimalPrimes_eq_subsingleton_self]
  obtain ⟨i,ni⟩ := hi.2.2
  exact ⟨fun _ hf t ↦ homogeneousComponent_mem_of_mem (homogeneousIdeal_map_coefficients ι I hi.1) hf t,
    prime,i,fun h ↦ ni ((geometricComponent_contracts I J min).le
      (show X i ∈ J.comap (MvPolynomial.map ι) by change MvPolynomial.map ι (X i) ∈ J; rwa [map_X]))⟩

theorem zeroLocus_extend_coefficients {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n : ℕ} (I : Ideal (Poly K n)) :
    zeroLocus E (I.map (MvPolynomial.map (algebraMap K E))) = zeroLocus E I := by
  ext x
  change (∀ f ∈ I.map _, aeval x f = 0) ↔ ∀ f ∈ I, aeval x f = 0
  constructor
  · intro hx g hg
    have v : eval x (MvPolynomial.map (algebraMap K E) g) = 0 := hx _ (Ideal.mem_map_of_mem _ hg)
    simpa only [eval_map,aeval_def] using v
  · intro hx
    have sub : I.map (MvPolynomial.map (algebraMap K E)) ≤ vanishingIdeal E {x} :=
      Ideal.map_le_iff_le_comap.mpr (fun g hg ↦ (mem_vanishingIdeal_singleton_iff _ _).mpr
        (by change eval x (MvPolynomial.map (algebraMap K E) g) = 0; rw [eval_map]; exact hx g hg))
    exact fun f hf ↦ (mem_vanishingIdeal_singleton_iff _ _).mp (sub hf)

/-- A bounded extra integer row separates one chosen point from every
other point in a finite fibre of cardinality at most δ. -/
theorem separating_fibre_row {k : Type*} [Field k] [CharZero k] {n δ : ℕ}
    (S : Set (Vec k n)) (fin : S.Finite) (bound : S.ncard ≤ δ) (x : Vec k n) :
    ∃ row : Fin n → ℤ, (∀ j, (row j).natAbs ≤ δ) ∧ ∀ z ∈ S,
      eval z (linForm (fun i ↦ (row i:k))) = eval x (linForm (fun i ↦ (row i:k))) → z = x := by
  classical
  let T := fin.toFinset.erase x
  let e := T.equivFin.symm
  have diff (i) : ((e i).val - x) ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp (e i).property).1
  have card : T.card ≤ δ := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    ((Set.ncard_eq_toFinset_card S fin).symm ▸ bound)
  obtain ⟨row,small,avoid⟩ := bounded_integer_row _ diff card
  refine ⟨row,small,fun z hz val ↦ ?_⟩
  by_contra h
  let z' : T := ⟨z,Finset.mem_erase.mpr ⟨h,fin.mem_toFinset.mpr hz⟩⟩
  obtain ⟨i,hi⟩ := e.surjective z'
  apply avoid i
  rw [hi]
  simpa [z',linForm,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using val

/-- For any nonzero geometric point, one bounded matrix is centre-free
with finite fibres and has a singleton fibre at that point. All entries
are at most the embedded degree in absolute value. -/
theorem boundedProjection_at_point {K E : Type*} [Field K] [Field E] [IsAlgClosed E]
    [CharZero E] [Algebra K E] {n d δ : ℕ} (I : Ideal (Poly K n))
    (hi : IsProjectiveIdeal I) (geom : primeGeometric I) (deg : DimDegree I d δ) (pos : 0 < δ)
    (x : Vec E n) (hx : x ∈ zeroLocus E I) (nx : x ≠ 0) :
    ∃ A : Matrix (Fin (d+2)) (Fin n) ℤ, (∀ i j, (A i j).natAbs ≤ δ) ∧
      (∀ z ∈ zeroLocus E I, intMap A z = 0 → z = 0) ∧
      (∀ y : Vec E (d+2), (zeroLocus E I ∩ (intMap A ⁻¹' {y})).Finite) ∧
      ∀ z ∈ zeroLocus E I, intMap A z = intMap A x → z = x := by
  let J := I.map (MvPolynomial.map (algebraMap K E))
  have dj := (dimDegree_map_coefficients (algebraMap K E) I hi.1).mpr deg
  obtain ⟨M,small,centre,_,_,fibres⟩ :=
    boundedFiniteProjection J (projectiveIdeal_geometric_extension I hi geom) dj pos
  rw [zeroLocus_extend_coefficients] at centre fibres
  obtain ⟨fin,card⟩ := fibres (intMap M x)
  obtain ⟨row,sr,sep⟩ := separating_fibre_row _ fin (card (fun h ↦ nx (centre x hx h))) x
  let A : Matrix (Fin (d+2)) (Fin n) ℤ := fun i j ↦ Fin.cases (row j) (fun l ↦ M l j) i
  have tail (z : Vec E n) (i) : intMap A z i.succ = intMap M z i := by simp [intMap,A]
  have head (z : Vec E n) : intMap A z 0 = eval z (linForm (fun i ↦ (row i:E))) := by simp [intMap,A,linForm]
  have tailEq (z : Vec E n) (y : Vec E (d+2)) (h : intMap A z = y) :
      intMap M z = Fin.tail y := funext fun i ↦ (tail z i).symm.trans (congrFun h i.succ)
  refine ⟨A,Fin.cases sr (fun i ↦ small i),fun z hz h ↦ centre z hz (tailEq z 0 h),fun y ↦ ?_,?_⟩
  · exact (fibres (Fin.tail y)).1.subset (fun z hz ↦ ⟨hz.1,tailEq z y hz.2⟩)
  · intro z hz h
    exact sep z ⟨hz,funext fun i ↦ (tail z i).symm.trans ((congrFun h i.succ).trans (tail x i))⟩
      ((head z).symm.trans ((congrFun h 0).trans (head x)))

end DimensionGrowth
