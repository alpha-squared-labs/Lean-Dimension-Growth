/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Algebra.Order.AbsoluteValue.Int

/-! The Plücker height is bounded by the product of the successive
minima, uniformly in the subspace, including the zero subspace. -/

public noncomputable section
open NumberField Module
open scoped BigOperators

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem minimumVectors (U : Submodule K (Vec K n)) (j : ℕ) (hr : j ≤ finrank K U) :
    ∃ v : Fin j → Vec K n, LinearIndependent K v ∧
      ∀ i, v i ∈ (U : Set _) ∩ integralBox K n (2*relMinimum U (i.val+1)) := by
  induction j with
  | zero => exact ⟨Fin.elim0,linearIndependent_empty_type,fun i ↦ i.elim0⟩
  | succ j ih =>
    obtain ⟨v,hv,box⟩ := ih (by omega)
    let W := Submodule.span K (Set.range v)
    let T := 2*relMinimum U (j+1)
    have hj := relMinimum_one_le U (by omega : 1 ≤ j+1) hr
    have rank := rank_of_relMinimum_lt U hr (by dsimp [T]; linarith : relMinimum U (j+1) < T)
    have hW : finrank K W = j := by simp only [W,finrank_span_eq_card hv,Fintype.card_fin]
    have ex : ∃ z ∈ (U : Set _) ∩ integralBox K n T, z ∉ W := by
      by_contra! bad
      have le : integralBoxSpan U T ≤ W := Submodule.span_le.mpr bad
      have := Submodule.finrank_mono le
      omega
    obtain ⟨z,hz,hn⟩ := ex
    refine ⟨Fin.snoc v z,hv.finSnoc hn,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last,Fin.val_last] using hz
    | cast i => simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using box i

/-- A basis of short integral points chosen in increasing order of the
relative K-minima. -/
theorem relativeMinimumBasis (U : Submodule K (Vec K n)) :
    ∃ b : Basis (Fin (finrank K U)) K U, ∀ i,
      (b i : Vec K n) ∈ integralBox K n (2*relMinimum U (i.val+1)) := by
  obtain ⟨v,hv,box⟩ := minimumVectors U _ le_rfl
  let w (i : Fin (finrank K U)) : U := ⟨v i,(box i).1⟩
  have hw : LinearIndependent K w := LinearIndependent.of_comp U.subtype hv
  let b := basisOfLinearIndependentOfCardEqFinrank' w hw (Fintype.card_fin _)
  refine ⟨b, fun i ↦ ?_⟩
  simpa only [b,coe_basisOfLinearIndependentOfCardEqFinrank',w] using (box i).2

/-- Any basis yields the same relative height of the full tuple of
maximal minors, with repetitions and zero minors allowed. -/
theorem planeHeight_eq_minors (U : Submodule K (Vec K n)) {r : ℕ} (b : Basis (Fin r) K U) :
    planeHeight U = Height.mulHeight (fun c : Fin r → Fin n ↦
      (Matrix.of fun i j ↦ (b i : Vec K n) (c j)).det) := by
  classical
  have rank : r = finrank K U := by simpa using (finrank_eq_card_basis b).symm
  subst r
  let b₀ := Module.finBasis K U
  let M := (b₀.toMatrix b).transpose
  let minor (u : Basis (Fin (finrank K U)) K U) (c : Fin (finrank K U) → Fin n) :=
    Matrix.of (fun i j ↦ (u i : Vec K n) (c j))
  have hM : M.det ≠ 0 := by
    have det := congrArg Matrix.det (b₀.toMatrix_mul_toMatrix_flip b)
    rw [Matrix.det_mul,Matrix.det_one] at det
    rw [Matrix.det_transpose]
    exact left_ne_zero_of_mul (det ▸ one_ne_zero)
  have eq (c) : M * minor b₀ c = minor b c := by
    ext i j
    have h := congrArg (fun z : U ↦ (z : Vec K n) (c j)) (b₀.sum_repr (b i))
    simpa only [M, minor, Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
      Matrix.of_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  have tup : (fun c ↦ (minor b c).det) = M.det • (fun c ↦ (minor b₀ c).det) := by
    funext c
    rw [← eq,Matrix.det_mul]; rfl
  change Height.mulHeight (fun c ↦ (minor b₀ c).det) = Height.mulHeight (fun c ↦ (minor b c).det)
  rw [tup,Height.mulHeight_smul_eq_mulHeight _ hM]

/-- A simultaneous archimedean bound on an integral tuple bounds its relative height. -/
theorem tupleHeight_le_house {I : Type*} [Finite I] (x : I → 𝓞 K) {T : ℝ} (hT : 1 ≤ T)
    (h : ∀ i (v : InfinitePlace K), v (x i : K) ≤ T) :
    Height.mulHeight (fun i ↦ (x i : K)) ≤ T^finrank ℚ K := by
  classical
  by_cases hx : x = 0
  · subst x
    change Height.mulHeight (0 : I → K) ≤ _
    rw [Height.mulHeight_zero]
    exact one_le_pow₀ hT
  obtain ⟨i₀,hi₀⟩ := Function.ne_iff.mp hx
  let : Nonempty I := ⟨i₀⟩
  let J := Ideal.span (Set.range x)
  have index : (1:ℝ) ≤ J.absNorm := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (by
      intro eq
      have mem : x i₀ ∈ J := Ideal.subset_span (Set.mem_range_self i₀)
      apply hi₀
      change x i₀ = 0
      simpa only [eq,Submodule.mem_bot] using mem))
  calc
    _ ≤ Height.mulHeight (fun i ↦ (x i : K))*J.absNorm := le_mul_of_one_le_right (Height.mulHeight_pos _).le index
    _ = _ := integralTupleHeight x hx
    _ ≤ ∏ v : InfinitePlace K, T^v.mult := Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg ((apply_nonneg v (x i₀ : K)).trans (Finite.le_ciSup_of_le i₀ le_rfl)) _)
      (fun v _ ↦ pow_le_pow_left₀ ((apply_nonneg v (x i₀ : K)).trans (Finite.le_ciSup_of_le i₀ le_rfl))
        (ciSup_le fun i ↦ h i v) _)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]

theorem planeHeight_le_minima (U : Submodule K (Vec K n)) :
    planeHeight U ≤ ((n.factorial : ℝ)^finrank ℚ K * 2^n) *
      ∏ i : Fin (finrank K U), relMinimum U (i.val+1) := by
  classical
  let d := finrank ℚ K
  let r := finrank K U
  have hr : r ≤ n := (Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun K)
  obtain ⟨b,box⟩ := relativeMinimumBasis U
  let R (i : Fin r) := (2*relMinimum U (i.val+1))^((d:ℝ)⁻¹)
  have twoμ (i : Fin r) : 1 ≤ 2*relMinimum U (i.val+1) := by
    linarith [relMinimum_one_le U (by omega : 1 ≤ i.val+1) i.isLt]
  have hR (i) : 1 ≤ R i := Real.one_le_rpow (twoμ i) (by positivity)
  have powR (i) : R i^d = 2*relMinimum U (i.val+1) :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans (twoμ i)) Module.finrank_pos.ne'
  let z (i : Fin r) (j : Fin n) : 𝓞 K := ⟨(b i : Vec K n) j,(box i).1 j⟩
  let Δ (c : Fin r → Fin n) := (Matrix.of fun i j ↦ z i (c j)).det
  have co (c) : (Δ c : K) = (Matrix.of fun i j ↦ (b i : Vec K n) (c j)).det :=
    RingHom.map_det (algebraMap (𝓞 K) K) _
  let T := (r.factorial : ℝ) * ∏ i, R i
  have fac : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have one : 1 ≤ T := one_le_mul_of_one_le_of_one_le fac (Finset.one_le_prod₀ (fun i _ ↦ hR i))
  have size (c : Fin r → Fin n) (v : InfinitePlace K) : v (Δ c : K) ≤ T := by
    rw [co,Matrix.det_apply]
    refine (v.val.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin r), ∏ i, R i := Finset.sum_le_sum fun σ _ ↦ by
        rw [v.val.map_units_int_smul,map_prod,← Equiv.prod_comp σ R]
        apply Finset.prod_le_prod₀ (fun _ _ ↦ apply_nonneg ..)
        exact fun i _ ↦ le_of_pow_le_pow_left₀ Module.finrank_pos.ne' (zero_le_one.trans (hR _))
          ((box (σ i)).2 (c i) v |>.trans_eq (powR _).symm)
      _ = _ := by simp [T,Fintype.card_perm]
  rw [planeHeight_eq_minors U b, ← funext co]
  refine (tupleHeight_le_house Δ one size).trans ?_
  calc
    T^d = ((r.factorial:ℝ)^d*2^r)* ∏ i : Fin r, relMinimum U (i.val+1) := by
      rw [show T = _ from rfl, mul_pow,← Finset.prod_pow]
      simp_rw [powR]
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]
    _ ≤ _ := by
      have h : (r.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hr
      apply mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) h d)
        (pow_le_pow_right₀ (by norm_num) hr) (by positivity) (by positivity))
      exact Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (relMinimum_one_le U (by omega) i.isLt)

end DimensionGrowth
