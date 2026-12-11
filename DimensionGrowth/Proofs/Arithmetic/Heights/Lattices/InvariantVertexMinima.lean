/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Reductions
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
import Mathlib.GroupTheory.IndexNSmul

/-! The two relative minima used in `Claim.invariantVertexSmallHeight` on an invariant hyperplane section. -/

public noncomputable section
open Module NumberField
open scoped BigOperators

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- The first two vectors of a minimum frame span one rational plane.
Both minima of the plane are compared with the corresponding minima of
the original subspace. -/
theorem firstTwoMinimaPlane (E : Submodule K (Vec K n)) (rank : 2 ≤ finrank K E) :
    ∃ D ≤ E, finrank K D = 2 ∧
      relMinimum D 1 ≤ 2 * relMinimum E 1 ∧ relMinimum D 2 ≤ 2 * relMinimum E 2 := by
  classical
  obtain ⟨b, box⟩ := relativeMinimumBasis E
  let j (i : Fin 2) : Fin (finrank K E) := ⟨i, lt_of_lt_of_le i.isLt rank⟩
  let z (i : Fin 2) : Vec K n := b (j i)
  have ind : LinearIndependent K z := (b.linearIndependent.map' E.subtype (by simp)).comp j
    (fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin (finrank K E) ↦ i.val) h))
  let D := Submodule.span K (Set.range z)
  have dim : finrank K D = 2 := (finrank_span_eq_card ind).trans (Fintype.card_fin _)
  have mem (i : Fin 2) : z i ∈ D := Submodule.subset_span (Set.mem_range_self i)
  have first : 0 ≤ relMinimum E 1 := zero_le_one.trans (relMinimum_one_le E le_rfl (by omega))
  have second : 0 ≤ relMinimum E 2 := zero_le_one.trans (relMinimum_one_le E (by decide) rank)
  refine ⟨D, Submodule.span_le.mpr ?_, dim, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (b (j i)).property
  · have short : z 0 ∈ integralBoxSpan D (2 * relMinimum E 1) :=
      Submodule.subset_span ⟨mem 0, box (j 0)⟩
    apply relMinimum_le_of_rank D (by positivity)
    exact Submodule.one_le_finrank_iff.mpr fun zero ↦
      ind.ne_zero 0 ((Submodule.mem_bot K).mp (zero ▸ short))
  · have inside : D ≤ integralBoxSpan D (2 * relMinimum E 2) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have small := box (j i)
      have le := relMinimum_mono E i.isLt rank
      exact Submodule.subset_span ⟨mem i, small.1,
        fun k v ↦ (small.2 k v).trans (mul_le_mul_of_nonneg_left le (by norm_num))⟩
    exact relMinimum_le_of_rank D (by positivity) (dim.ge.trans (Submodule.finrank_mono inside))

/-- Ordered minima in rank at least three give the critical bound
`μ₁ μ₂² ≤ M B` from the product bound `∏ μᵢ ≤ M B^(e/3)`. -/
theorem firstTwoMinima_weighted (E : Submodule K (Vec K n)) (rank : 3 ≤ finrank K E)
    {M B : ℝ} (hM : 1 ≤ M) (hB : 0 ≤ B)
    (budget : (∏ i : Fin (finrank K E), relMinimum E (i.val+1)) ≤
      M * B ^ ((finrank K E : ℝ) / 3)) :
    relMinimum E 1 * relMinimum E 2 ^ 2 ≤ M * B := by
  let e := finrank K E
  have rankEq : finrank K E = 3 + (e - 3) := by dsimp only [e]; omega
  have firstThree := minimaPrefix_pow_le E rankEq
  rw [← rankEq] at firstThree
  have three : (∏ i : Fin 3, relMinimum E (i.val+1)) ≤ M * B := by
    apply le_of_pow_le_pow_left₀ (show finrank K E ≠ 0 by omega) (mul_nonneg (zero_le_one.trans hM) hB)
    refine firstThree.trans ((pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦
      zero_le_one.trans (relMinimum_one_le E (by omega) i.isLt)) budget 3).trans ?_)
    have powerB : (B ^ ((finrank K E : ℝ) / 3)) ^ 3 = B ^ finrank K E := by
      rw [← Real.rpow_mul_natCast hB]
      push_cast
      rw [div_mul_cancel₀ _ (by norm_num), Real.rpow_natCast]
    rw [mul_pow, powerB, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM rank) (pow_nonneg hB _)
  simp [Fin.prod_univ_succ] at three
  have p := zero_le_one.trans (relMinimum_one_le E (by decide : 1 ≤ 1) (by omega))
  have q := zero_le_one.trans (relMinimum_one_le E (by decide : 1 ≤ 2) (by omega))
  have ordered := relMinimum_mono E (by decide : 2 ≤ 3) rank
  nlinarith only [three, mul_nonneg (mul_nonneg p q) (sub_nonneg.mpr ordered)]

/-- The three bounds in (Q.twodirections) hold in the same saturated
plane, with a single constant chosen before the ambient subspace and box. -/
theorem smallHeight_twoMinimaPlane (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, A ≤ C ∧ ∀ (E : Submodule K (Vec K n)) (B : ℝ), 0 ≤ B →
      3 ≤ finrank K E → planeHeight E ≤ A * B ^ ((finrank K E : ℝ) / 3) →
      ∃ D ≤ E, finrank K D = 2 ∧
        relMinimum D 1 * relMinimum D 2 ≤ C * B ∧
        Real.sqrt (relMinimum D 1) * relMinimum D 2 ≤ C * Real.sqrt B ∧
        relMinimum D 2 ≤ C * B := by
  obtain ⟨L, hL, minima⟩ := lattice K n
  let C := 8 * (L * A)
  have hLA : A ≤ L * A := le_mul_of_one_le_left (zero_le_one.trans hA) hL
  have hC : A ≤ C := hLA.trans (le_mul_of_one_le_left ((zero_le_one.trans hA).trans hLA) (by norm_num))
  refine ⟨C, hC, ?_⟩
  intro E B hB rank height
  have budget := (minima E).2.1.trans (mul_le_mul_of_nonneg_left height (zero_le_one.trans hL))
  rw [← mul_assoc] at budget
  have weighted := firstTwoMinima_weighted E rank (hA.trans hLA) hB budget
  obtain ⟨D, sub, dim, first, second⟩ := firstTwoMinimaPlane E (by omega)
  let p := relMinimum D 1
  let q := relMinimum D 2
  have hp : 1 ≤ p := relMinimum_one_le D le_rfl (by omega)
  have hq : 1 ≤ q := relMinimum_one_le D (by decide) dim.ge
  have estimate : p*q^2 ≤ C*B := calc
    _ ≤ (2 * relMinimum E 1) * (2 * relMinimum E 2)^2 := mul_le_mul first
      (pow_le_pow_left₀ (zero_le_one.trans hq) second 2) (sq_nonneg _)
      ((zero_le_one.trans hp).trans first)
    _ = 8 * (relMinimum E 1 * relMinimum E 2^2) := by ring
    _ ≤ _ := by dsimp only [C]; linarith only [weighted]
  have pq : p*q ≤ C*B := (mul_le_mul_of_nonneg_left
    (show q ≤ q^2 by nlinarith [mul_nonneg (zero_le_one.trans hq) (sub_nonneg.mpr hq)])
    (zero_le_one.trans hp)).trans estimate
  refine ⟨D, sub, dim, pq, ?_, (le_mul_of_one_le_left (zero_le_one.trans hq) hp).trans pq⟩
  have scale : 1 ≤ C := hA.trans hC
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (zero_le_one.trans scale) (Real.sqrt_nonneg B))
  change (Real.sqrt p * q)^2 ≤ (C * Real.sqrt B)^2
  rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hp), Real.sq_sqrt hB]
  exact estimate.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [mul_nonneg (zero_le_one.trans scale) (sub_nonneg.mpr scale)] : C ≤ C^2) hB)

/-- Above the bounded height range the shortest vector of the selected
plane is in the original box and is therefore a nonvertex direction. -/
theorem twoShortPlane_nonvertex {F : Poly K n} (D : Submodule K (Vec K n))
    (dim : finrank K D = 2) {A B : ℝ} (hB : 0 ≤ B) (large : 4*A ≤ B)
    (prod : relMinimum D 1 * relMinimum D 2 ≤ A*B) (free : shortFree F B) :
    ∃ w ∈ D, w ∈ integralBox K n B ∧ w ∉ vertex F := by
  obtain ⟨b, box⟩ := relativeMinimumBasis D
  let j : Fin (finrank K D) := ⟨0, by omega⟩
  let w : Vec K n := b j
  have pos : 0 ≤ relMinimum D 1 := zero_le_one.trans (relMinimum_one_le D le_rfl (by omega))
  have ord := relMinimum_mono D (by decide : 1 ≤ 2) dim.ge
  have cap : 2 * relMinimum D 1 ≤ B := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hB
    nlinarith only [mul_le_mul_of_nonneg_left ord pos, prod, mul_le_mul_of_nonneg_right large hB]
  have inside : w ∈ integralBox K n B :=
    ⟨(box j).1, fun i v ↦ ((box j).2 i v).trans cap⟩
  exact ⟨w, (b j).property, inside, fun vert ↦ b.ne_zero j (Subtype.ext (free w ⟨vert, inside⟩))⟩

/-- Separate the points of the original box by their integral residues
modulo two. Within a class half a difference is integral and stays in
the box. No two distinct members can differ by a vector in the vertex. -/
theorem shortFree_vertexResidues {F : Poly K n} {B : ℝ} (hB : 0 ≤ B)
    (free : shortFree F B) :
    ∃ (Q : Type) (_ : Fintype Q), Fintype.card Q = 2^(n * finrank ℚ K) ∧
      ∃ key : (integralBox K n B) → Q, ∀ x y, key x = key y →
        x.val - y.val ∈ vertex F → x = y := by
  classical
  let R := Fin n → 𝓞 K
  let N := (nsmulAddMonoidHom (α := R) 2).range
  let Q := R ⧸ N
  have classes : Nat.card Q = 2^(n * finrank ℚ K) := by
    change N.index = _
    rw [show N.index = 2^finrank ℤ R from AddSubgroup.index_range_nsmul R 2]
    simp [R, finrank_pi_fintype, RingOfIntegers.rank]
  let : Finite Q := Nat.finite_of_card_ne_zero (classes.trans_ne (by positivity))
  let : Fintype Q := Fintype.ofFinite _
  let lift (x : integralBox K n B) : R := fun i ↦ ⟨x.val i, x.property.1 i⟩
  refine ⟨Q, inferInstance, by simpa only [Nat.card_eq_fintype_card] using classes,
    fun x ↦ QuotientAddGroup.mk (lift x), ?_⟩
  intro x y same vert
  obtain ⟨z, hz⟩ : ∃ z : R, (2:ℕ) • z = lift x - lift y :=
    QuotientAddGroup.eq_iff_sub_mem.mp same
  let w : Vec K n := fun i ↦ (z i : K)
  have twice (i : Fin n) : 2*w i = x.val i - y.val i := by
    have t : (2:ℕ) • z i = lift x i - lift y i := congrFun hz i
    calc
      2*w i = algebraMap (𝓞 K) K ((2:ℕ) • z i) := by rw [two_mul, two_nsmul, map_add]
      _ = algebraMap (𝓞 K) K (lift x i - lift y i) := congrArg _ t
      _ = x.val i - y.val i := map_sub (algebraMap (𝓞 K) K) (lift x i) (lift y i)
  have difference : (2:K) • w = x.val - y.val := funext twice
  let T := B ^ ((finrank ℚ K : ℝ)⁻¹)
  have positive : 0 ≤ T := Real.rpow_nonneg hB _
  have power : T ^ finrank ℚ K = B := Real.rpow_inv_natCast_pow hB finrank_pos.ne'
  have box : w ∈ integralBox K n B := by
    refine ⟨fun i ↦ (z i).property, fun i v ↦ ?_⟩
    have hx := le_of_pow_le_pow_left₀ finrank_pos.ne' positive ((x.property.2 i v).trans_eq power.symm)
    have hy := le_of_pow_le_pow_left₀ finrank_pos.ne' positive ((y.property.2 i v).trans_eq power.symm)
    have diam := v.val.sub_le_add (x.val i) (y.val i)
    change v (x.val i - y.val i) ≤ v (x.val i) + v (y.val i) at diam
    rw [← twice, map_mul, show v (2:K) = 2 by simpa using v.map_natCast 2] at diam
    exact (pow_le_pow_left₀ (apply_nonneg ..) (by linarith : v (w i) ≤ T) _).trans_eq power
  let deriv := Fintype.linearCombination K (fun i ↦ MvPolynomial.pderiv i F)
  change deriv (x.val - y.val) = 0 at vert
  rw [← difference, map_smul] at vert
  have wz := free w ⟨(smul_eq_zero.mp vert).resolve_left (by norm_num), box⟩
  exact Subtype.ext (sub_eq_zero.mp (difference.symm.trans (by rw [wz, smul_zero])))

/-- For the bound from short directions in the invariant vertex, the plane and the enlarged
coefficient constant are chosen before invoking the counting estimate. Its vertex test takes place
in the original box. -/
theorem invariantVertexSmallHeight_of_twoShortDirections
    (lattice : Claim.latticeMinima) (pairCount : Claim.twoShortDirections) :
    Claim.invariantVertexSmallHeight := by
  intro K _ _ n A η hA hη
  obtain ⟨M, hAM, select⟩ := smallHeight_twoMinimaPlane lattice K n A hA
  obtain ⟨C, pos, count⟩ := pairCount K n M η (hA.trans hAM) hη
  refine ⟨C, pos, ?_⟩
  intro F H E B cubic normal hB coeff sectionInv rank free height
  have unit : 1 ≤ B := by linarith
  have nonneg := zero_le_one.trans unit
  obtain ⟨D, sub, dim, prod, weight, last⟩ := select E B nonneg rank height
  apply count F H E D B cubic normal hB (coeff.trans ?_) sectionInv rank ?_ sub dim prod weight last
  · exact mul_le_mul hAM (Real.rpow_le_rpow_of_exponent_le unit hAM) (Real.rpow_nonneg nonneg _)
      (zero_le_one.trans (hA.trans hAM))
  · intro v hv
    exact free v ⟨hv.1, hv.2.1, fun i w ↦ (hv.2.2 i w).trans (le_mul_of_one_le_left nonneg hA)⟩

end DimensionGrowth
