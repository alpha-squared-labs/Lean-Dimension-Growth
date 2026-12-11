/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticePacking
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Rational points on a number-field line with its original Plücker height. -/

public noncomputable section
namespace DimensionGrowth

/-- Both lattice inequalities used for a projective line hold in every
rank. The same constant works for every subspace and affine translate. -/
theorem latticeHeightAndPacking (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D ≥ (1 : ℝ), ∀ U : Submodule K (Vec K n),
      planeHeight U ≤ D * ∏ i : Fin (Module.finrank K U), relMinimum U (i.val+1) ∧
      ∀ x B, 1 ≤ B → CardBound (translateSet U x ∩ integralBox K n B)
        (D * ∏ i : Fin (Module.finrank K U), max 1 (B/relMinimum U (i.val+1))) := by
  let d := Module.finrank ℚ K
  let a := (n.factorial:ℝ)^d * 2^n
  let b := ((8:ℝ)^d)^n
  refine ⟨max a b, (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8))).trans (le_max_right ..),?_⟩
  intro U
  constructor
  · exact (planeHeight_le_minima U).trans (mul_le_mul_of_nonneg_right (le_max_left a b)
      (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (relMinimum_one_le U (by omega) i.isLt)))
  · intro x B hB
    exact (translatedBox_minima U x B hB).weaken (mul_le_mul_of_nonneg_right (le_max_right a b)
      (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left ..)))

/-- The last inequality needed for LATT, the upper bound on the product
of minima in terms of the relative Plücker height. -/
theorem latticeMinima_of_reverse_bound
    (rev : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ E : ℝ, ∀ U : Submodule K (Vec K n),
      (∏ i : Fin (Module.finrank K U), relMinimum U (i.val+1)) ≤ E*planeHeight U) : Claim.latticeMinima := by
  intro K _ _ n
  obtain ⟨D,hD,lattice⟩ := latticeHeightAndPacking K n
  obtain ⟨E,hE⟩ := rev K n
  refine ⟨max D E,hD.trans (le_max_left ..),?_⟩
  intro U r M
  obtain ⟨height,pack⟩ := lattice U
  refine ⟨height.trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (relMinimum_one_le U (by omega) i.isLt))),
    (hE U).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Height.mulHeight_pos _).le),?_⟩
  intro x B hB
  exact (pack x B hB).weaken (mul_le_mul_of_nonneg_right (le_max_left ..)
    (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans (le_max_left ..)))

theorem lineCount : Claim.lineCount := by
  classical
  intro K _ _ n
  obtain ⟨b, hb, balanced⟩ := balancedRepresentative K
  obtain ⟨D, hD, lattice⟩ := latticeHeightAndPacking K n
  let A := max 1 b
  have hA : 1 ≤ A := le_max_left ..
  let C := max 1 (D^2*A^2)
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro U hr B hB
  let J := planeHeight U
  have hJ : 0 < J := Height.mulHeight_pos _
  let T := A*B
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hA (by linarith)
  let S := atHeight (linearPoints U) B
  have hsfin : S.Finite := atHeight_finite _ _
  by_cases hsmall : S.ncard ≤ 1
  · refine ⟨hsfin, ((Nat.cast_le_one (α := ℝ)).mpr hsmall).trans ?_⟩
    exact one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_right (div_nonneg (sq_nonneg B) hJ.le))
  choose a ha hab using balanced n
  let z (P : Point K n) := a P • P.rep
  have hz (P) : z P ≠ 0 := smul_ne_zero (ha P) P.rep_ne_zero
  have hproject (P) : Projectivization.mk K (z P) (hz P) = P :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a P, rfl⟩).trans P.mk_rep
  have hinj : Function.Injective z := by
    intro P Q he
    rw [← hproject P, ← hproject Q]
    congr 1
  have hmem (P) (hP : P ∈ S) : z P ∈ (U : Set _) ∩ integralBox K n T := by
    have hx := hab P
    refine ⟨U.smul_mem (a P) hP.1, hx.1, fun i v ↦ (hx.2 i v).trans ?_⟩
    exact mul_le_mul (le_max_right ..) hP.2 P.mulHeight_pos.le (zero_le_one.trans hA)
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := (Set.one_lt_ncard_iff hsfin).mp (lt_of_not_ge hsmall)
  let f : Fin 2 → Vec K n := ![z P, z Q]
  have hli : LinearIndependent K f := by
    have hi := (Projectivization.linearIndependent_pair_iff_ne.mpr hPQ).units_smul
      (![Units.mk0 _ (ha P), Units.mk0 _ (ha Q)] : Fin 2 → Kˣ)
    convert hi using 1
    ext j; fin_cases j <;> rfl
  let W := Submodule.span K ((U : Set _) ∩ integralBox K n T)
  have hsub : Submodule.span K (Set.range f) ≤ W := Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hmem P hP
    · exact hmem Q hQ)
  have hdim : 2 ≤ Module.finrank K W := by
    simpa only [finrank_span_eq_card hli, Fintype.card_fin] using Submodule.finrank_mono hsub
  let μ := relMinimum U
  have hlo (j : ℕ) : 0 ≤ μ j := Real.sInf_nonneg fun _ h ↦ h.1
  have hhi (j : ℕ) (hj : j ≤ 2) : μ j ≤ T :=
    csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one.trans hT, hj.trans hdim⟩
  have hmin := lattice U
  rw [hr] at hmin
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one] at hmin
  obtain ⟨height, pack⟩ := hmin
  change J ≤ D*(μ 1*μ 2) at height
  have hprod : 0 < μ 1*μ 2 := pos_of_mul_pos_right (hJ.trans_le height) (zero_le_one.trans hD)
  have h₁ := pos_of_mul_pos_left hprod (hlo 2)
  have h₂ := pos_of_mul_pos_right hprod (hlo 1)
  have hbox := pack 0 T hT
  change CardBound (translateSet U 0 ∩ integralBox K n T)
    (D*(max 1 (T/μ 1) * max 1 (T/μ 2))) at hbox
  rw [max_eq_right ((one_le_div h₁).mpr (hhi 1 (by decide))),
    max_eq_right ((one_le_div h₂).mpr (hhi 2 le_rfl))] at hbox
  have count := Set.ncard_le_ncard_of_injOn z (s := S)
    (t := translateSet U 0 ∩ integralBox K n T) (fun P hP ↦ by
      simpa [translateSet] using hmem P hP) hinj.injOn hbox.1
  refine ⟨hsfin, (Nat.cast_le.mpr count).trans (hbox.2.trans ?_)⟩
  calc
    D*(T/μ 1*(T/μ 2)) = D*T^2/(μ 1*μ 2) := by ring
    _ ≤ (D^2*A^2)*(B^2/J) := by
      apply (div_le_iff₀ hprod).mpr
      calc
        D*T^2 = D*T^2/J*J := (div_mul_cancel₀ _ hJ.ne').symm
        _ ≤ D*T^2/J*(D*(μ 1*μ 2)) := mul_le_mul_of_nonneg_left height
          (div_nonneg (mul_nonneg (zero_le_one.trans hD) (sq_nonneg _)) hJ.le)
        _ = _ := by dsimp only [T]; ring
    _ ≤ C*(1+B^2/J) := mul_le_mul (le_max_right ..) (by linarith)
      (div_nonneg (sq_nonneg _) hJ.le) (zero_le_one.trans hC)

theorem lineCount_of_minima : Inference.lineCount := fun _ ↦ lineCount

end DimensionGrowth
