/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import TauCeti.LinearAlgebra.Submodule.Primitive
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.Combinatorics.Pigeonhole

/-! An integral coordinate projection for a rational plane.
A basis of its saturated lattice has a primitive tuple of maximal minors. -/

public noncomputable section
open Module Matrix
open scoped BigOperators nonZeroDivisors

namespace DimensionGrowth

/-- An integer matrix with an integer left inverse has coprime maximal minors. -/
private theorem primitiveMinors {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℤ)
    (B : Matrix (Fin r) (Fin n) ℤ) (h : B * A = 1) :
    Finset.univ.gcd (fun c : Fin r → Fin n ↦ (A.submatrix c id).det) = 1 := by
  classical
  let minor (c : Fin r → Fin n) := (A.submatrix c id).det
  let g := Finset.univ.gcd minor
  have dvd : g ∣ (B * A).det := by
    rw [Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
    exact Finset.dvd_sum fun c _ ↦ dvd_mul_of_dvd_right
      (Finset.gcd_dvd (f := minor) (Finset.mem_univ c)) _
  rw [h, Matrix.det_one] at dvd
  exact Finset.normalize_gcd.symm.trans (normalize_eq_one.mpr (isUnit_of_dvd_one dvd))

/-- The integer columns of a rational basis can be chosen to span the
saturated lattice. In particular the height is attained by an integer minor. -/
theorem rationalPlane_primitiveBasis {n : ℕ} (U : Submodule ℚ (Vec ℚ n)) :
    ∃ (r : ℕ) (b : Basis (Fin r) ℚ U) (A : Matrix (Fin n) (Fin r) ℤ),
      (∀ j i, (b j : Vec ℚ n) i = (A i j : ℚ)) ∧
      Finset.univ.gcd (fun c : Fin r → Fin n ↦ (A.submatrix c id).det) = 1 := by
  classical
  let incl := (Algebra.linearMap ℤ ℚ).compLeft (Fin n)
  let f := (U.mkQ.restrictScalars ℤ) ∘ₗ incl
  let L := LinearMap.ker f
  have mem (z : Vec ℤ n) : z ∈ L ↔ incl z ∈ U := Submodule.Quotient.mk_eq_zero U
  let : IsTorsionFree ℤ ((Vec ℚ n) ⧸ U) := IsTorsionFree.trans ℚ
  have tf : IsTorsionFree ℤ ((Vec ℤ n) ⧸ L) :=
    f.quotKerEquivRange.injective.moduleIsTorsionFree (R := ℤ) _ (map_smul _)
  obtain ⟨T, hT⟩ := (L.exists_isCompl_iff_isTorsionFree_quotient).mpr tf
  let r := finrank ℤ L
  let e := Module.finBasis ℤ L
  let w (i : Fin r) : U := ⟨incl (e i), (mem _).mp (e i).property⟩
  have hi : LinearIndependent ℚ w := by
    apply LinearIndependent.of_comp U.subtype
    have h := e.linearIndependent.map' L.subtype L.ker_subtype
    exact (linearIndependent_algebraMap_comp_iff (S := ℚ) (v := fun i ↦ (e i : Vec ℤ n))).2 h
  have span : ⊤ ≤ Submodule.span ℚ (Set.range w) := by
    intro x _
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (x : Vec ℚ n)
    choose z hz using hd
    have hd₀ : (d.val : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.property
    have hz' : incl z = (d.val : ℚ) • (x : Vec ℚ n) := funext fun i ↦ by
      change (z i : ℚ) = (d.val : ℚ) * (x : Vec ℚ n) i
      simpa using hz i
    let y : L := ⟨z, (mem z).mpr (hz' ▸ U.smul_mem _ x.property)⟩
    have repr : (d.val : ℚ) • x = ∑ i, (e.repr y i : ℚ) • w i := by
      apply Subtype.ext
      rw [Submodule.coe_smul_of_tower, ← hz']
      have eq := congrArg (fun t : L ↦ incl t.val) (e.sum_repr y)
      simpa only [Submodule.coe_sum, map_sum, Submodule.coe_smul_of_tower, map_smul,
        Int.cast_smul_eq_zsmul, y, w] using eq.symm
    apply (Submodule.smul_mem_iff _ hd₀).mp
    rw [repr]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let F := L.subtype ∘ₗ e.equivFun.symm.toLinearMap
  let G := e.equivFun.toLinearMap ∘ₗ L.projectionOnto T hT
  have split : G ∘ₗ F = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change e.equivFun (L.projectionOnto T hT (e.equivFun.symm x)) = x
    rw [Submodule.projectionOnto_apply_left, LinearEquiv.apply_symm_apply]
  have eqA (i j) : LinearMap.toMatrix' F i j = (e j : Vec ℤ n) i := by
    simp [LinearMap.toMatrix'_apply, F, Basis.equivFun_symm_apply, Pi.single_apply]
  refine ⟨r, Basis.mk hi span, LinearMap.toMatrix' F, ?_, primitiveMinors _ (LinearMap.toMatrix' G) ?_⟩
  · intro j i
    rw [Basis.coe_mk, eqA]; rfl
  · rw [← LinearMap.toMatrix'_comp, split, LinearMap.toMatrix'_id]

/-- A pivot minor of a saturated integral basis attains the relative
Plücker height over the rationals. The pivot bounds every row replacement. -/
theorem rationalPlane_maximalMinor {n : ℕ} (U : Submodule ℚ (Vec ℚ n)) :
    ∃ (r : ℕ) (b : Basis (Fin r) ℚ U) (A : Matrix (Fin n) (Fin r) ℤ) (c : Fin r → Fin n),
      (∀ j i, (b j : Vec ℚ n) i = (A i j : ℚ)) ∧
      (A.submatrix c id).det ≠ 0 ∧
      (∀ e : Fin r → Fin n, |(A.submatrix e id).det| ≤ |(A.submatrix c id).det|) ∧
      (((A.submatrix c id).det.natAbs : ℕ) : ℝ) = planeHeight U := by
  classical
  obtain ⟨r, b, A, hb, primitive⟩ := rationalPlane_primitiveBasis U
  let minor (c : Fin r → Fin n) := (A.submatrix c id).det
  have nonzero : ∃ c, minor c ≠ 0 := by
    by_contra! h
    have eq := (Finset.gcd_eq_zero_iff (s := Finset.univ)).mpr (fun i _ ↦ h i)
    exact zero_ne_one (eq.symm.trans primitive)
  obtain ⟨c₀, hc₀⟩ := nonzero
  let : Nonempty (Fin r → Fin n) := ⟨c₀⟩
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite (f := fun e ↦ |minor e|)
  have maximal (e) : |minor e| ≤ |minor c| := hc ▸ Finite.le_ciSup_of_le e le_rfl
  have castMinor (e) : (minor e : ℚ) = (Matrix.of fun i j ↦ (b i : Vec ℚ n) (e j)).det := by
    change (Int.castRingHom ℚ) _ = _
    rw [RingHom.map_det, ← Matrix.det_transpose]
    congr 1
    ext i j
    exact (hb i (e j)).symm
  refine ⟨r, b, A, c, hb, abs_pos.mp ((abs_pos.mpr hc₀).trans_le (maximal c₀)), maximal, ?_⟩
  rw [planeHeight_eq_minors U b, ← funext castMinor]
  change _ = Height.mulHeight (Int.cast ∘ minor)
  rw [Rat.mulHeight_eq_max_abs_of_gcd_eq_one primitive, ← hc]
  change (Int.natAbs (minor c) : ℝ) = ((|minor c| : ℤ) : ℝ)
  rw [Int.abs_eq_natAbs, Int.cast_natCast]

/-- Cramer's rule at a largest minor controls every coordinate of a
lattice vector by the selected coordinates, uniformly in the matrix. -/
private theorem boundByPivot {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℤ) (c : Fin r → Fin n)
    (hn : (A.submatrix c id).det ≠ 0)
    (hm : ∀ e : Fin r → Fin n, |(A.submatrix e id).det| ≤ |(A.submatrix c id).det|)
    (z : Fin r → ℤ) {T : ℤ}
    (hz : ∀ i, |(A.submatrix c id *ᵥ z) i| ≤ T) (j : Fin n) :
    |(A *ᵥ z) j| ≤ (r : ℤ) * T := by
  classical
  let M := A.submatrix c id
  let t := M.transpose.cramer (A j)
  have ht (i) : |t i| ≤ |M.det| := by
    have eq : (M.transpose.updateCol i (A j)).transpose =
        A.submatrix (Function.update c i j) id := by
      ext k l
      by_cases h : k = i <;> simp [M, Function.update, h]
    change |(M.transpose.updateCol i (A j)).det| ≤ _
    rw [← Matrix.det_transpose, eq]
    exact hm _
  have relation : t ⬝ᵥ (M *ᵥ z) = M.det * (A *ᵥ z) j := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_cramer, Matrix.det_transpose,
      smul_dotProduct]
    rfl
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr hn)).mp
  calc
    |M.det| * |(A *ᵥ z) j| = |t ⬝ᵥ (M *ᵥ z)| := by rw [relation, abs_mul]
    _ ≤ ∑ i, |t i * (M *ᵥ z) i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : Fin r, |M.det| * T := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (ht i) (hz i) (abs_nonneg _) (abs_nonneg _)
    _ = |M.det| * (r * T) := by simp; ring

/-- The projection of the integer columns onto the pivot coordinates
has index the absolute pivot determinant. -/
private theorem pivotIndex {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (hm : M.det ≠ 0) :
    Nat.card ((Fin r → ℤ) ⧸ M.mulVecLin.range) = M.det.natAbs := by
  let e := LinearEquiv.ofInjective M.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hm)
  have eq := Submodule.natAbs_det_equiv M.mulVecLin.range e
  change (LinearMap.det M.mulVecLin).natAbs = _ at eq
  simpa only [Matrix.det_mulVecLin] using eq.symm

/-- Over ℚ, all ranks satisfy the reverse product bound. Project an
integer grid modulo the pivot lattice. Differences within one residue
class give distinct points of U whose other coordinates are controlled
by Cramer's rule. Comparing with packing cancels the grid width. -/
theorem rationalPlane_minimaProduct (n : ℕ) (U : Submodule ℚ (Vec ℚ n)) :
    (∏ i : Fin (finrank ℚ U), relMinimum U (i.val + 1)) ≤
      ((8 : ℝ) ^ n * (n + 1) ^ n) * planeHeight U := by
  classical
  obtain ⟨r, b, A, c, hb, hn, hm, height⟩ := rationalPlane_maximalMinor U
  have hr : finrank ℚ U = r := (finrank_eq_card_basis b).trans (Fintype.card_fin r)
  have rn : r ≤ n := hr ▸ (Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun ℚ)
  let M := A.submatrix c id
  let Q := (Fin r → ℤ) ⧸ M.mulVecLin.range
  have idx : Nat.card Q = M.det.natAbs := pivotIndex M hn
  let : Finite Q := Nat.finite_of_card_ne_zero (idx ▸ Int.natAbs_ne_zero.mpr hn)
  let := Fintype.ofFinite Q
  have cardQ : (Fintype.card Q : ℝ) = planeHeight U := by
    rw [← Nat.card_eq_fintype_card, idx]; exact height
  obtain ⟨T, hT, span⟩ := integralBoxSpan_exhausts U
  let N := ⌈T⌉₊
  have hN : T ≤ (N : ℝ) := Nat.le_ceil _
  have posN : 0 < (N : ℝ) := zero_lt_one.trans_le (hT.trans hN)
  let W := (n + 1 : ℝ) * N
  have nW : (N : ℝ) ≤ W := le_mul_of_one_le_left posN.le (by simp)
  have above (i : Fin (finrank ℚ U)) : relMinimum U (i.val + 1) ≤ W :=
    (relMinimum_le_of_rank U (zero_le_one.trans hT) (j := i.val + 1)
      (by rw [span]; exact i.isLt)).trans (hN.trans nW)
  let μ := ∏ i : Fin (finrank ℚ U), relMinimum U (i.val + 1)
  have hμ : 0 < μ := Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (relMinimum_one_le U (by omega) i.isLt)
  let D := translateSet U 0 ∩ integralBox ℚ n W
  have pack : CardBound D ((8 : ℝ) ^ n * (W ^ r / μ)) := by
    have p := translatedBox_above_minima U 0 ((hT.trans hN).trans nW) above
    simpa only [finrank_self, pow_one, hr] using p
  have heightPos : 0 < planeHeight U := Height.mulHeight_pos _
  let G := Fin r → Fin N
  let y (a : G) (i : Fin r) : ℤ := (a i).val
  let key (a : G) : Q := Submodule.Quotient.mk (y a)
  have total : Fintype.card Q • ((N : ℝ) ^ r / planeHeight U) ≤ (Fintype.card G : ℝ) := by
    rw [nsmul_eq_mul, cardQ, mul_comm (planeHeight U), div_mul_cancel₀ _ heightPos.ne']
    simp [G]
  obtain ⟨q, big⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card key total
  let S := Finset.univ.filter (fun a ↦ key a = q)
  have size : (N : ℝ) ^ r / planeHeight U ≤ S.card := big
  have ne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast
    (div_pos (pow_pos posN _) (Height.mulHeight_pos _)).trans_le size)
  obtain ⟨p, hp⟩ := ne
  have lifts (a : S) : ∃ z : Fin r → ℤ, M *ᵥ z = y a.val - y p :=
    (Submodule.Quotient.eq M.mulVecLin.range).mp
      ((Finset.mem_filter.mp a.property).2.trans (Finset.mem_filter.mp hp).2.symm)
  choose z hz using lifts
  let point (a : S) (j : Fin n) : ℚ := (A *ᵥ z a) j
  have coord (a : S) : point a = ∑ i, ((z a i : ℤ) : ℚ) • (b i : Vec ℚ n) := by
    funext j
    simp [point, Matrix.mulVec, dotProduct, hb, mul_comm]
  have small (a : S) (j : Fin n) : |(A *ᵥ z a) j| ≤ r * (N : ℤ) := by
    apply boundByPivot A c hn hm
    intro i
    change |(M *ᵥ z a) i| ≤ _
    rw [hz]
    change |((a.val i).val : ℤ) - (p i).val| ≤ N
    have ha := (a.val i).isLt
    have hp := (p i).isLt
    exact abs_le.mpr ⟨by omega, by omega⟩
  have mem (a : S) : point a ∈ D := by
    refine ⟨?_, fun j ↦ isIntegral_intCast _, fun j v ↦ ?_⟩
    · change point a - 0 ∈ U
      rw [sub_zero, coord]
      exact U.sum_mem fun i _ ↦ U.smul_mem _ (b i).property
    · change v (((A *ᵥ z a) j : ℤ) : ℚ) ^ finrank ℚ ℚ ≤ W
      rw [finrank_self, pow_one, NumberField.InfinitePlace.map_intCast, Int.norm_eq_abs]
      calc
        _ ≤ (r : ℝ) * N := by exact_mod_cast small a j
        _ ≤ W := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le rn) posN.le
  have inj : Function.Injective point := by
    intro a a' eq
    apply Subtype.ext
    funext i
    apply Fin.ext
    have eqZ : (M *ᵥ z a) i = (M *ᵥ z a') i := Int.cast_injective (α := ℚ) (congrFun eq (c i))
    rw [hz, hz] at eqZ
    exact Int.ofNat_inj.mp (sub_left_inj.mp eqZ)
  have : Finite D := pack.1
  have count := Nat.card_le_card_of_injective (fun a : S ↦ (⟨point a, mem a⟩ : D))
    (fun _ _ h ↦ inj (congrArg Subtype.val h))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at count
  have both := (size.trans (Nat.cast_le.mpr count)).trans pack.2
  rw [← mul_div_assoc] at both
  have h := (div_le_div_iff₀ (Height.mulHeight_pos _) hμ).mp both
  apply (mul_le_mul_iff_right₀ (pow_pos posN r)).mp
  calc
    (N : ℝ) ^ r * μ ≤ 8 ^ n * W ^ r * planeHeight U := h
    _ = (N : ℝ) ^ r * ((8 ^ n * (n + 1 : ℝ) ^ r) * planeHeight U) := by rw [show W = _ from rfl, mul_pow]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp : (1 : ℝ) ≤ n + 1) rn)
          (by positivity)) heightPos.le) (pow_nonneg posN.le _)

end DimensionGrowth
