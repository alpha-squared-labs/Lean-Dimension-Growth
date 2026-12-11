/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalFrame
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import TauCeti.LinearAlgebra.Matrix.Determinant.SumElim
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Plücker height of a common kernel, in the original relative height
and with the dot product over the ground field. -/

public noncomputable section
open Module Matrix NumberField
open scoped BigOperators Matrix

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private theorem injective_of_minor_ne_zero {r n : ℕ} (A : Matrix (Fin r) (Fin n) K)
    {c : Fin r → Fin n} (hc : rowMinor A c ≠ 0) : Function.Injective c := by
  intro i j eq
  by_contra ne
  exact hc (Matrix.det_zero_of_column_eq ne (fun _ ↦ by simp [eq]))

/-- All nonzero ordered minors occur among the permutations of any fixed
list of distinct columns; the extra minors with repeated columns are zero. -/
private theorem height_permutedMinors {r n : ℕ} (A : Matrix (Fin r) (Fin n) K)
    (c : Fin r → Fin n) (hc : Function.Injective c) :
    Height.mulHeight (fun σ : Equiv.Perm (Fin n) ↦ rowMinor A (σ ∘ c)) =
      Height.mulHeight (rowMinor A) := by
  classical
  apply le_antisymm (Height.mulHeight_comp_le (fun σ : Equiv.Perm (Fin n) ↦ σ ∘ c) (rowMinor A))
  rw [Height.mulHeight_eq_mulHeight_restrict_support (rowMinor A)]
  choose perm hperm using fun i : Function.support (rowMinor A) ↦
    Equiv.Perm.exists_extending_pair c i.val hc (injective_of_minor_ne_zero A i.property)
  have eq (i : Function.support (rowMinor A)) : perm i ∘ c = i.val := funext (hperm i)
  let p := fun σ : Equiv.Perm (Fin n) ↦ rowMinor A (σ ∘ c)
  have restrict : (fun i : Function.support (rowMinor A) ↦ rowMinor A i.val) = p ∘ perm :=
    funext fun i ↦ congrArg (rowMinor A) (eq i).symm
  rw [restrict]
  exact Height.mulHeight_comp_le perm p

omit [NumberField K] in
theorem some_minor_ne_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι κ K)
    (hi : LinearIndependent K A.row) : ∃ c, rowMinor A c ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hi.mulVec_surjective
  by_contra! zero
  have eq := rowMinor_mul_right A T id
  simp only [zero, mul_zero, Finset.sum_const_zero, hT] at eq
  simp [rowMinor] at eq

omit [NumberField K] in
/-- A full row frame belongs to a Grassmann chart obtained by selecting
original columns. The equivalence also lists all the complementary columns. -/
theorem independentFrame_pivot {r s n : ℕ} (A : Matrix (Fin r) (Fin n) K)
    (hi : LinearIndependent K A.row) (dim : r + s = n) :
    ∃ e : Fin r ⊕ Fin s ≃ Fin n, IsUnit (A.submatrix id (e ∘ Sum.inl)).det := by
  obtain ⟨c, hc⟩ := some_minor_ne_zero A hi
  let e : Fin r ⊕ Fin s ≃ Fin n := finSumFinEquiv.trans (finCongr dim)
  obtain ⟨σ, eq⟩ := Equiv.Perm.exists_extending_pair (e ∘ Sum.inl) c
    (e.injective.comp Sum.inl_injective) (injective_of_minor_ne_zero A hc)
  refine ⟨e.trans σ, ?_⟩
  rw [show (e.trans σ) ∘ Sum.inl = c from funext eq]
  exact isUnit_iff_ne_zero.mpr hc

omit [NumberField K] in
/-- For complementary column lists, the ratio between a kernel minor
and the complementary normal minor is independent of both lists up to sign. -/
theorem complementary_minor_identity {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (X : Matrix ι ν K) (A : Matrix κ ν K)
    (ker : LinearMap.ker A.mulVecLin ≤ Submodule.span K (Set.range X.row))
    (hi : LinearIndependent K A.row) (e : ι ⊕ κ ≃ ν) :
    ∃ d : K, ∀ σ : Equiv.Perm ν,
      let x := rowMinor X (σ ∘ e ∘ Sum.inl)
      let a := rowMinor A (σ ∘ e ∘ Sum.inr)
      x = d * a ∨ x = -(d * a) := by
  classical
  choose w hw using fun j : κ ↦ hi.mulVec_surjective (Pi.single j 1)
  let D := (Matrix.of fun i j ↦ Sum.elim X.row w i (e j)).det
  refine ⟨D, fun σ ↦ ?_⟩
  let f := e.trans σ
  let u (i : κ) : ν → K := Pi.single (f (Sum.inr i)) (1 : K)
  let B := Matrix.of fun i j ↦ Sum.elim X.row u i (f j)
  have blocks : B = Matrix.fromBlocks (X.submatrix id (f ∘ Sum.inl))
      (X.submatrix id (f ∘ Sum.inr)) 0 1 := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp [B, u, f.injective.eq_iff]
    · simp [B, u, Pi.single_apply, Matrix.one_apply, f.injective.eq_iff, eq_comm]
  have square : Matrix.of A.row * (Matrix.of u).transpose = A.submatrix id (f ∘ Sum.inr) := by
    ext i j
    simp [u, Matrix.mul_apply, Pi.single_apply, Function.swap]
  let τ : Equiv.Perm (ι ⊕ κ) := e.trans f.symm
  have reorder : (Matrix.of fun i j ↦ Sum.elim X.row u i (e j)) = B.submatrix id τ := by
    ext i j
    simp [B, τ]
  have eq := TauCeti.Matrix.det_sumElim_eq_det_mul e (x := X.row) (y := A.row) ker hw u
  rw [reorder, Matrix.det_permute', blocks, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one, square] at eq
  change ((τ.sign : ℤ) : K) * rowMinor X (f ∘ Sum.inl) = rowMinor A (f ∘ Sum.inr) * D at eq
  change rowMinor X (f ∘ Sum.inl) = D * rowMinor A (f ∘ Sum.inr) ∨
    rowMinor X (f ∘ Sum.inl) = -(D * rowMinor A (f ∘ Sum.inr))
  rcases Int.units_eq_one_or τ.sign with pos | neg
  · left
    simpa only [pos, Units.val_one, Int.cast_one, one_mul, mul_comm D] using eq
  · right
    apply neg_eq_iff_eq_neg.mp
    simpa [neg, mul_comm D] using eq

omit [NumberField K] in
private theorem commonKernel_dimension {r n : ℕ} (A : Matrix (Fin r) (Fin n) K)
    (hi : LinearIndependent K A.row) : finrank K (LinearMap.ker A.mulVecLin) + r = n := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hi.mulVec_surjective, finrank_top,
    Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  exact (Nat.add_comm ..).trans h

/-- The Plücker height of the common zero space of independent linear
forms equals the height of their full tuple of maximal minors. -/
theorem commonKernel_planeHeight {r n : ℕ} (A : Matrix (Fin r) (Fin n) K)
    (hi : LinearIndependent K A.row) :
    planeHeight (LinearMap.ker A.mulVecLin) = Height.mulHeight (rowMinor A) := by
  classical
  let U := LinearMap.ker A.mulVecLin
  let s := finrank K U
  let b := finBasis K U
  let X := Matrix.of fun i ↦ (b i : Vec K n)
  have independent : LinearIndependent K X.row := b.linearIndependent.map' U.subtype U.ker_subtype
  have span : Submodule.span K (Set.range X.row) = U := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; exact (b i).property))
    simp only [finrank_span_eq_card independent, Fintype.card_fin, le_refl]
  have sizes : s + r = n := commonKernel_dimension A hi
  let e : Fin s ⊕ Fin r ≃ Fin n := finSumFinEquiv.trans (finCongr sizes)
  let left := e ∘ Sum.inl
  let right := e ∘ Sum.inr
  have hl : Function.Injective left := e.injective.comp Sum.inl_injective
  have hr : Function.Injective right := e.injective.comp Sum.inr_injective
  obtain ⟨d, sign⟩ := complementary_minor_identity X A span.ge hi e
  have hd : d ≠ 0 := by
    obtain ⟨c, hc⟩ := some_minor_ne_zero X independent
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair left c hl (injective_of_minor_ne_zero X hc)
    have h := sign σ
    change rowMinor X (σ ∘ left) = d * rowMinor A (σ ∘ right) ∨
      rowMinor X (σ ∘ left) = -(d * rowMinor A (σ ∘ right)) at h
    intro zero
    simp [zero, show σ ∘ left = c from funext hσ, hc] at h
  calc
    _ = Height.mulHeight (rowMinor X) := planeHeight_eq_minors U b
    _ = Height.mulHeight (fun σ : Equiv.Perm (Fin n) ↦ rowMinor X (σ ∘ left)) :=
      (height_permutedMinors X left hl).symm
    _ = Height.mulHeight (d • fun σ : Equiv.Perm (Fin n) ↦ rowMinor A (σ ∘ right)) :=
      Height.mulHeight_eq_of_forall_eq_or_eq_neg sign
    _ = _ := (Height.mulHeight_smul_eq_mulHeight _ hd).trans (height_permutedMinors A right hr)

/-- Independent integral normals of relative widths Rᵢ cut out a space
of height at most C(K,n) ∏ Rᵢ, uniformly in all the rows and their rank. -/
theorem commonKernel_height_le_widths (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (r : ℕ) (z : Fin r → Vec K n) (R : Fin r → ℝ),
      LinearIndependent K z → (∀ i, z i ∈ integralBox K n (R i)) →
      planeHeight (LinearMap.ker (Matrix.of z).mulVecLin) ≤ C * ∏ i, R i := by
  classical
  obtain ⟨C, hC, bounds⟩ := latticeHeightAndPacking K n
  refine ⟨C, hC, ?_⟩
  intro r z R independent box
  let V := Submodule.span K (Set.range z)
  let b := Basis.span independent
  have hr : finrank K V = r := (finrank_span_eq_card independent).trans (Fintype.card_fin r)
  let e := finCongr hr
  have nonneg (i : Fin r) : 0 ≤ R i := by
    obtain ⟨j, _⟩ := Function.ne_iff.mp (independent.ne_zero i)
    let v : InfinitePlace K := Classical.arbitrary _
    exact (pow_nonneg (apply_nonneg v _) _).trans ((box i).2 j v)
  have width := minimaProduct_le_boxProduct V (z ∘ e) (independent.comp e e.injective)
    (R ∘ e) (fun i ↦ nonneg _) (fun i ↦ ⟨Submodule.subset_span (Set.mem_range_self (e i)), box _⟩)
  rw [commonKernel_planeHeight (Matrix.of z) independent]
  have height : planeHeight V = Height.mulHeight (rowMinor (Matrix.of z)) := by
    rw [planeHeight_eq_minors V b]
    apply congrArg Height.mulHeight
    funext c
    apply congrArg Matrix.det
    ext i j
    exact congrFun (Basis.coe_span_apply independent i) (c j)
  rw [← height]
  exact (bounds V).1.trans (mul_le_mul_of_nonneg_left
    (width.trans_eq (Equiv.prod_comp e R)) (zero_le_one.trans hC))

/-- Every projective point in Pⁿ lies in a codimension-k subspace whose
relative height to the n-th power is ≪ H_K(a)^k. For n = 5 and k = 2
this gives the three-space at the start of the cubic fourfold count. -/
theorem shortSectionThroughPoint (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k ≤ n) :
    ∃ C > (0 : ℝ), ∀ a : Vec K (n + 1), a ≠ 0 →
      ∃ U : Submodule K (Vec K (n + 1)), a ∈ U ∧ finrank K U + k = n + 1 ∧
        planeHeight U ^ n ≤ C * Height.mulHeight a ^ k := by
  obtain ⟨D, hD, heights⟩ := commonKernel_height_le_widths K (n + 1)
  obtain ⟨c, hc, normals⟩ := shortNormalFrame K n k hk
  refine ⟨D ^ n * c, mul_pos (pow_pos (zero_lt_one.trans_le hD) _) hc, ?_⟩
  intro a ha
  obtain ⟨z, R, hi, hz, prod⟩ := normals a ha
  let A := Matrix.of z
  let U := LinearMap.ker A.mulVecLin
  refine ⟨U, ?_, commonKernel_dimension A hi, ?_⟩
  · change A *ᵥ a = 0
    exact funext fun i ↦ (dotProduct_comm (z i) a).trans (hz i).1
  · calc
      planeHeight U ^ n ≤ (D * ∏ i, R i) ^ n :=
        pow_le_pow_left₀ (Height.mulHeight_pos _).le (heights k z R hi fun i ↦ (hz i).2) n
      _ ≤ D ^ n * (c * Height.mulHeight a ^ k) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left prod (pow_nonneg (zero_le_one.trans hD) _)
      _ = _ := (mul_assoc ..).symm

end DimensionGrowth
