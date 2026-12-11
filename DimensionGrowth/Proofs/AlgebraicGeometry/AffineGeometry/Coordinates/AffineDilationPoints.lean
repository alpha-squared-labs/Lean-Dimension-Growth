/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.AffineCubicClosure
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights

/-! Relative heights of the points [x-a : l] in a translated affine chart.
The integer l is of order B^(1/[K:ℚ]). -/

@[expose] public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def dilationVector (a x : Vec k n) (l : k) := Fin.append (x-a) (fun _ : Fin 1 ↦ l)

theorem dilationVector_ne_zero (a x : Vec k n) {l : k} (nl : l ≠ 0) : dilationVector a x l ≠ 0 :=
  fun eq ↦ nl (by simpa only [dilationVector,Fin.append_right,Pi.zero_apply] using congrFun eq ((0 : Fin 1).natAdd n))

def dilationPoint (a : Vec k n) {l : k} (nl : l ≠ 0) (x : Vec k n) : Point k (n+1) :=
  Projectivization.mk k (dilationVector a x l) (dilationVector_ne_zero a x nl)

theorem dilationPoint_injective (a : Vec k n) {l : k} (nl : l ≠ 0) :
    Function.Injective (dilationPoint a nl) := by
  intro x y eq
  obtain ⟨b,scale⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp eq
  have last : b*l = l := by
    simpa only [dilationVector,Pi.smul_apply,smul_eq_mul,Fin.append_right] using
      congrFun scale ((0 : Fin 1).natAdd n)
  have one : b = 1 := mul_right_cancel₀ nl (last.trans (one_mul l).symm)
  rw [one,one_smul] at scale
  funext i
  have equalDifferences : x i - a i = y i - a i := by
    simpa only [dilationVector,Fin.append_left,Pi.sub_apply] using (congrFun scale (i.castAdd 1)).symm
  exact sub_left_inj.mp equalDifferences

theorem dilationPoint_mem_iff {a x : Vec k n} {l : k} (nl : l ≠ 0) {m : ℕ}
    {P : Poly k (n+1)} (hom : P.IsHomogeneous m) :
    dilationPoint a nl x ∈ hypersurface P ↔ eval (dilationVector a x l) P = 0 := by
  obtain ⟨u,eq⟩ := Projectivization.exists_smul_eq_mk_rep k _ (dilationVector_ne_zero a x nl)
  change eval (Projectivization.mk k _ _).rep P = 0 ↔ _
  rw [← eq,Units.smul_def,hom.eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero m u.ne_zero)]

private theorem positiveNat_height (K : Type) [Field K] [NumberField K] (l : ℕ) (hl : 1 ≤ l) :
    Height.mulHeight₁ (l : K) = (l : ℝ)^finrank ℚ K := by
  let z : Fin 2 → 𝓞 K := ![(l:𝓞 K),1]
  have nz : z ≠ 0 := fun h ↦ (one_ne_zero : (1:𝓞 K) ≠ 0) (congrFun h 1)
  have unit : Ideal.span (Set.range z) = ⊤ := (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨1,rfl⟩)
  have arch (v : InfinitePlace K) : (⨆ i, v (z i : K)) = (l:ℝ) := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      fin_cases i
      · simp [z, v.map_natCast]
      · simpa [z] using (show (1:ℝ) ≤ l by exact_mod_cast hl)
    · apply Finite.le_ciSup_of_le (0 : Fin 2)
      simp [z, v.map_natCast]
  have eq := integralTupleHeight z nz
  rw [unit,Ideal.absNorm_top,Nat.cast_one,mul_one] at eq
  have vals : (fun i ↦ (z i:K)) = ![(l:K),1] := funext fun i ↦ by fin_cases i <;> simp [z]
  rw [Height.mulHeight₁_eq_mulHeight,← vals,eq,show (∏ v : InfinitePlace K, (⨆ i, v (z i : K))^v.mult) =
    (l:ℝ)^finrank ℚ K by simp only [arch,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]]

/-- The height gained by the dilation and the upper bound on every lifted
point hold for a single integer l and every shift in the finite table. -/
theorem dilationPoint_box_scale (K : Type) [Field K] [NumberField K] (seeds : Finset (Vec ℤ n)) :
    ∃ M ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∃ (l : ℕ) (nl : (l : K) ≠ 0),
      B^((finrank ℚ K:ℝ)⁻¹) ≤ (l:ℝ) ∧ B^3 ≤ Height.mulHeight₁ ((l : K)^3) ∧
      ∀ a ∈ seeds, ∀ x ∈ integralBox K n B,
        (dilationPoint (fun i ↦ (a i : K)) nl x).mulHeight ≤ M*B := by
  classical
  let U : ℝ := ∑ a ∈ seeds, ∑ i, ‖a i‖
  have nonneg : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have size {a} (ha : a ∈ seeds) (i) : ‖a i‖ ≤ U := calc
    _ ≤ ∑ j, ‖a j‖ := Finset.single_le_sum (fun j _ ↦ norm_nonneg (a j)) (Finset.mem_univ i)
    _ ≤ U := Finset.single_le_sum (f := fun b : Vec ℤ n ↦ ∑ j, ‖b j‖)
      (fun b _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (b j)) ha
  let r := finrank ℚ K
  let H := 2+U
  have hH : 2 ≤ H := le_add_of_nonneg_right nonneg
  refine ⟨H^r,one_le_pow₀ (by linarith),?_⟩
  intro B hB
  let R := B^((r:ℝ)⁻¹)
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) (by positivity)
  have powR : R^r = B := Real.rpow_inv_natCast_pow (by linarith) finrank_pos.ne'
  let l := ⌈R⌉₊
  have hl : 1 ≤ l := Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hR)
  have nl : (l:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  refine ⟨l,nl,Nat.le_ceil R,?_,?_⟩
  · rw [Height.mulHeight₁_pow,positiveNat_height K l hl,← powR]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (zero_le_one.trans hR) (Nat.le_ceil R) r) 3
  intro a ha x hx
  let z := dilationVector (fun i ↦ (a i:K)) x (l:K)
  have entries (i : Fin (n+1)) : IsIntegral ℤ (z i) ∧ ∀ v : InfinitePlace K, v (z i) ≤ H*R := by
    cases i using Fin.addCases with
    | left i =>
      change IsIntegral ℤ (Fin.append _ _ (i.castAdd 1)) ∧ _
      simp only [z,dilationVector,Fin.append_left,Pi.sub_apply]
      refine ⟨(hx.1 i).sub (isIntegral_intCast _),fun v ↦ (v.val.sub_le_add _ _).trans ?_⟩
      have b := le_of_pow_le_pow_left₀ (Nat.ne_of_gt (finrank_pos (R := ℚ) (M := K))) (zero_le_one.trans hR)
        ((hx.2 i v).trans_eq powR.symm)
      exact (add_le_add b ((v.map_intCast _).le.trans (size ha i))).trans (by dsimp [H]; nlinarith)
    | right i =>
      simp only [z,dilationVector,Fin.append_right]
      exact ⟨isIntegral_natCast _,fun v ↦ (v.map_natCast _).le.trans
        ((Nat.ceil_lt_add_one (zero_le_one.trans hR)).le.trans (by nlinarith))⟩
  let y (i) : 𝓞 K := ⟨z i,(entries i).1⟩
  rw [dilationPoint,Projectivization.mulHeight_mk]
  exact (tupleHeight_le_house y (one_le_mul_of_one_le_of_one_le (by linarith) hR)
    (fun i v ↦ (entries i).2 v)).trans_eq (by rw [mul_pow,powR])

theorem dilationPoint_box (K : Type) [Field K] [NumberField K] (seeds : Finset (Vec ℤ n)) :
    ∃ M ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∃ (l : ℕ) (nl : (l : K) ≠ 0),
      B^3 ≤ Height.mulHeight₁ ((l : K)^3) ∧ ∀ a ∈ seeds, ∀ x ∈ integralBox K n B,
        (dilationPoint (fun i ↦ (a i : K)) nl x).mulHeight ≤ M*B := by
  obtain ⟨M,hM,choose⟩ := dilationPoint_box_scale K seeds
  refine ⟨M,hM,fun B hB ↦ ?_⟩
  obtain ⟨l,nl,_,height,points⟩ := choose B hB
  exact ⟨l,nl,height,points⟩

end DimensionGrowth
