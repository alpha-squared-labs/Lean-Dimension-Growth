/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RationalCongruenceFrame
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.ScalarLattice

/-! Restrict a degree-one residue congruence to the fixed integral basis of
the number field. Each block of [K:Q] independent rational directions
supplies a new K-direction. This gives relative, rather than absolute,
widths with product O_K(P). -/

public noncomputable section
open NumberField Module Matrix
open scoped BigOperators
namespace DimensionGrowth

private theorem selectFieldDirections {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin (n*finrank ℚ K) → Vec K n) (ind : LinearIndependent ℚ x)
    (m : ℕ) (hm : m ≤ n) :
    ∃ f : Fin m → Fin (n*finrank ℚ K), LinearIndependent K (x ∘ f) ∧
      ∀ i, (f i).val ≤ finrank ℚ K * i.val := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0,linearIndependent_empty_type,fun i ↦ i.elim0⟩
  | succ m ih =>
    let d := finrank ℚ K
    have hd : 0 < d := finrank_pos
    obtain ⟨g,hg,small⟩ := ih (by omega)
    let U := Submodule.span K (Set.range (x ∘ g))
    have rank : finrank K U = m := by simp only [U,finrank_span_eq_card hg,Fintype.card_fin]
    have room : d*m+1 ≤ n*d := by
      have := Nat.mul_le_mul_right d hm
      rw [Nat.succ_mul,Nat.mul_comm m d] at this
      omega
    let e := Fin.castLE room
    have independent := ind.comp e (Fin.castLE_injective _)
    obtain ⟨j,out⟩ : ∃ j : Fin (d*m+1), x (e j) ∉ U := by
      by_contra! bad
      have contain : Submodule.span ℚ (Set.range (x ∘ e)) ≤ U.restrictScalars ℚ :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr bad)
      have dim := Submodule.finrank_mono contain
      rw [finrank_span_eq_card independent,Fintype.card_fin] at dim
      have restriction : finrank ℚ (U.restrictScalars ℚ) = d*m :=
        (finrank_mul_finrank ℚ K U).symm.trans (by rw [rank])
      omega
    refine ⟨Fin.snoc g (e j),?_,?_⟩
    · have eq : x ∘ Fin.snoc g (e j) = Fin.snoc (x ∘ g) (x (e j)) :=
        funext (Fin.lastCases (by simp) (fun i ↦ by simp))
      rw [eq]; exact hg.finSnoc out
    · exact Fin.lastCases (by simpa [e] using Nat.le_of_lt_succ j.isLt)
        (fun i ↦ by simpa using small i)

/-- At any prime of residue degree one the actual tangent hyperplane
has a full independent integral frame with uniformly bounded product of
relative column widths. All constants precede the prime and the normal. -/
theorem tangentCongruence_shortFrame (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k),
    (Fintype.card k).Prime → ∀ l : Vec k n,
    ∃ (A : Matrix (Fin n) (Fin n) (𝓞 K)) (L : Fin n → ℝ), Monotone L ∧ (∀ j, 1 ≤ L j) ∧
      (A.map (algebraMap (𝓞 K) K)).det ≠ 0 ∧ l ᵥ* A.map red = 0 ∧
      (∀ i j, integralWidth (A i j:K) (L j)) ∧ ∏ j, L j ≤ C*Fintype.card k := by
  classical
  let d := finrank ℚ K
  have hd : 0 < d := finrank_pos
  obtain ⟨c,hc,expand⟩ := scalarBox_expansion K
  obtain ⟨D,hD,frame⟩ := rationalCongruence_frame (n*d)
  refine ⟨(c^d)^n*D,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ hc)) hD,?_⟩
  intro k _ _ red hp l
  let p := Fintype.card k
  let : NeZero p := ⟨hp.ne_zero⟩
  let φ := ZMod.ringEquivOfPrime k hp rfl
  let b (i : Fin d) : 𝓞 K := ⟨fieldIntegralBasis K i,fieldIntegralBasis_integral K i⟩
  let ord : Fin n × Fin d ≃ Fin (n*d) := finProdFinEquiv
  let coeff (i : Fin n × Fin d) := l i.1 * red (b i.2)
  obtain ⟨z,W,ordered,one,ind,tangent,width,prod⟩ := frame p (fun j ↦ φ.symm (coeff (ord.symm j)))
  let w (j : Fin (n*d)) : Vec (𝓞 K) n := fun i ↦ ∑ t, (z j (ord (i,t)):𝓞 K)*b t
  let x (j : Fin (n*d)) : Vec K n := fun i ↦ (w j i:K)
  have lift (j) : x j = expandFieldCoordinates K n (fun i ↦ (z j i:ℚ)) := by
    funext i
    rw [expandFieldCoordinates_apply]
    change algebraMap (𝓞 K) K (∑ t, _ * _) = _
    simp only [map_sum,map_mul,map_intCast,Algebra.smul_def]
    rfl
  have lin : LinearIndependent ℚ x := by
    rw [show x = (expandFieldCoordinates K n) ∘ (fun j i ↦ (z j i:ℚ)) from funext lift]
    exact ind.map' _ (expandFieldCoordinates K n).ker
  have fits (j) : x j ∈ integralBox K n ((c*W j)^d) := by
    rw [lift]
    apply expand _ _ _ (zero_le_one.trans (one j))
    refine ⟨fun _ ↦ isIntegral_intCast _,fun i v ↦ ?_⟩
    simpa only [finrank_self,pow_one,v.map_intCast,Int.norm_eq_abs] using width j i
  have on (j) : l ⬝ᵥ (red ∘ w j) = 0 := by
    have sum := congrArg φ (tangent j)
    simp only [map_sum,map_mul,map_intCast,RingEquiv.apply_symm_apply,map_zero] at sum
    have changeOrder := Equiv.sum_comp ord (fun t ↦ coeff (ord.symm t) * (z j t:k))
    rw [← changeOrder,Fintype.sum_prod_type] at sum
    change ∑ i, l i * red (∑ t, (z j (ord (i,t)):𝓞 K)*b t) = _
    simpa only [map_sum,map_mul,map_intCast,Finset.mul_sum,Equiv.symm_apply_apply,
      coeff,mul_assoc,mul_left_comm,mul_comm] using sum
  obtain ⟨f,indK,early⟩ := selectFieldDirections x lin n le_rfl
  let first (j : Fin n) := ord (j,⟨0,hd⟩)
  let L (j : Fin n) := (c*W (first j))^d
  let A : Matrix (Fin n) (Fin n) (𝓞 K) := Matrix.of fun i j ↦ w (f j) i
  have lo (j : Fin n) : f j ≤ first j := by
    change (f j).val ≤ 0 + d*j.val
    simpa using early j
  have widths (j) : 0 ≤ W j := zero_le_one.trans (one j)
  have mono : Monotone L := by
    intro i j hij
    apply pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hc) (widths (first i)))
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hc)
    apply ordered
    exact Nat.add_le_add_left (Nat.mul_le_mul_left d hij) 0
  have cols : LinearIndependent K (A.map (algebraMap (𝓞 K) K)).col := indK
  have onCols (j : Fin n) : (l ᵥ* A.map red) j = 0 := on (f j)
  refine ⟨A,L,mono,fun j ↦ one_le_pow₀ (one_le_mul_of_one_le_of_one_le hc (one _)),
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp cols)).ne_zero,
    funext onCols,fun i j ↦ ⟨(A i j).property,fun v ↦ ?_⟩,?_⟩
  · exact ((fits (f j)).2 i v).trans (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hc) (widths _))
      (mul_le_mul_of_nonneg_left (ordered (lo j)) (zero_le_one.trans hc)) d)
  · have block (i : Fin n) : W (first i)^d ≤ ∏ j : Fin d, W (ord (i,j)) := by
      rw [← Fin.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ ↦ widths _)
      intro j _
      apply ordered
      change 0+d*i.val ≤ j.val+d*i.val; omega
    calc
      ∏ i, L i = (c^d)^n * ∏ i, W (first i)^d := by simp [L,mul_pow,Finset.prod_mul_distrib]
      _ ≤ (c^d)^n * ∏ i, ∏ j : Fin d, W (ord (i,j)) := mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (widths _) _) (fun i _ ↦ block i)) (by positivity)
      _ = (c^d)^n * ∏ j, W j := by rw [← Fintype.prod_prod_type (fun t ↦ W (ord t)),Equiv.prod_comp]
      _ ≤ _ := (mul_le_mul_of_nonneg_left prod (by positivity : 0 ≤ (c^d)^n)).trans_eq (mul_assoc ..).symm
end DimensionGrowth
