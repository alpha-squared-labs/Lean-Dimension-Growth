/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldCandidateWitness
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.ShortCubicSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionPlanePoints

/-! Two distinct candidates with small fourth minimum determine a rational
parent. Its height is O(H^(5/3)), which lies below a fixed multiple of B
at the cutoff H ≤ A B^(4/7) of `Claim.fiveAndSixfolds`. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem frameSpan_mono_space {K : Type} [Field K] [NumberField K] {n : ℕ}
    {V U : Submodule K (Vec K n)} (le : V ≤ U) (T : ℝ) :
    integralBoxSpan V T ≤ integralBoxSpan U T :=
  Submodule.span_mono fun _ h ↦ ⟨le h.1,h.2⟩

private theorem relMinimum_le_of_inclusion {K : Type} [Field K] [NumberField K] {n i : ℕ}
    {V U : Submodule K (Vec K n)} (le : V ≤ U) (hi : 1 ≤ i) (rk : i ≤ finrank K V) :
    relMinimum U i ≤ relMinimum V i := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro T large
  have hT := (relMinimum_one_le V hi rk).trans large.le
  exact relMinimum_le_of_rank U (zero_le_one.trans hT)
    ((rank_of_relMinimum_lt V rk large).trans (Submodule.finrank_mono (frameSpan_mono_space le T)))

/-- Height and descent for a geometric parent containing two different
rational three-spaces. Only the height of the first and the two last
minima enter the bound. -/
theorem sixfold_commonParent_height (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1:ℝ), ∀ (W V : Submodule K (Vec K 8)) (P : Submodule (Alg K) (Vec (Alg K) 8)),
      finrank K W = 4 → finrank K V = 4 → V ≠ W → finrank (Alg K) P = 5 →
      baseSpace W ≤ P → baseSpace V ≤ P → ∀ T ≥ (1:ℝ), relMinimum W 4 ≤ T → relMinimum V 4 ≤ T →
        let U := rationalPart P
        finrank K U = 5 ∧ baseSpace U = P ∧ W ≤ U ∧ planeHeight U ≤ c*planeHeight W*T := by
  obtain ⟨a,ha,lattice⟩ := latticeMinima K 8
  refine ⟨a^2,one_le_pow₀ ha,?_⟩
  intro W V P rw₄ rv ne rp w v T hT smallW smallV U
  have wU : W ≤ U := fun x hx ↦ w (Submodule.subset_span ⟨x,hx,rfl⟩)
  have vU : V ≤ U := fun x hx ↦ v (Submodule.subset_span ⟨x,hx,rfl⟩)
  have joined : 4 < finrank K (W ⊔ V : Submodule K (Vec K 8)) := by
    by_contra! low
    have eq := Submodule.eq_of_le_of_finrank_le (show W ≤ W ⊔ V from le_sup_left) (low.trans_eq rw₄.symm)
    exact ne (Submodule.eq_of_le_of_finrank_eq (eq ▸ (show V ≤ W ⊔ V from le_sup_right) : V ≤ W)
      (rv.trans rw₄.symm))
  have upper := (Submodule.finrank_mono (baseSpace_rationalPart_le P))
  rw [baseSpace_finrank,rp] at upper
  have lower := Submodule.finrank_mono (sup_le wU vU)
  have rk : finrank K U = 5 := by change finrank K U ≤ 5 at upper; omega
  have last : relMinimum U 5 ≤ T := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    have inside (X : Submodule K (Vec K 8)) (hX : X ≤ U) (rX : finrank K X = 4)
        (small : relMinimum X 4 ≤ T) : X ≤ integralBoxSpan U t := by
      have full : integralBoxSpan X t = X := Submodule.eq_of_le_of_finrank_le (integralBoxSpan_le ..)
        (rX ▸ rank_of_relMinimum_lt X rX.ge (small.trans_lt ht))
      exact full ▸ frameSpan_mono_space hX t
    exact relMinimum_le_of_rank U (zero_le_one.trans (hT.trans ht.le)) <|
      joined.trans_le (Submodule.finrank_mono (sup_le (inside W wU rw₄ smallW) (inside V vU rv smallV)))
  have prodW := (lattice W).2.1
  rw [rw₄] at prodW
  have firstFour := Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun i : Fin 4 ↦ relMinimum U (i.val+1)) (g := fun i ↦ relMinimum W (i.val+1))
    (fun i _ ↦ zero_le_one.trans (relMinimum_one_le U (by omega) (by omega)))
    (fun i _ ↦ relMinimum_le_of_inclusion wU (by omega) (by omega))
  have height := (lattice U).1
  rw [rk,Fin.prod_univ_castSucc] at height
  change planeHeight U ≤ a*((∏ i : Fin 4, relMinimum U (i.val+1))*relMinimum U 5) at height
  refine ⟨rk,Submodule.eq_of_le_of_finrank_eq (baseSpace_rationalPart_le P) ((baseSpace_finrank U).trans (rk.trans rp.symm)),wU,?_⟩
  calc
    _ ≤ a*((∏ i : Fin 4, relMinimum U (i.val+1))*relMinimum U 5) := height
    _ ≤ a*((a*planeHeight W)*T) := mul_le_mul_of_nonneg_left (mul_le_mul (firstFour.trans prodW) last
      (zero_le_one.trans (relMinimum_one_le U (by decide) rk.ge))
      (mul_nonneg (zero_le_one.trans ha) (Height.mulHeight_pos _).le)) (zero_le_one.trans ha)
    _ = _ := by ring

/-- After paying for rational parents of height ≤ C B, every remaining
small-minimum candidate that has a geometric parent is isolated among
the remaining small-minimum candidates. C is chosen before F, B and H. -/
theorem sixfold_smallParent_isolated (K : Type) [Field K] [NumberField K] {A : ℝ} (hA : 1 ≤ A) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K 8) (B H : ℝ), 1 ≤ B → 1 ≤ H → H ≤ A*B^(4/7:ℝ) →
      ∀ S : Set (Submodule K (Vec K 8)),
      (∀ W ∈ S, finrank K W = 4 ∧ planeHeight W ≤ 2*H ∧ relMinimum W 4 ≤ H^(2/3:ℝ) ∧
        ∃ p : Point K 8, p.rep ∈ W ∧ p ∉ shortLinearComponentPoints F 4 (C*B)) →
      ∀ W ∈ S, (∃ P : Submodule (Alg K) (Vec (Alg K) 8), finrank (Alg K) P = 5 ∧
        (∀ x ∈ P, eval x (geometric F) = 0) ∧ baseSpace W ≤ P) → isolatedInCubicParent F S W := by
  obtain ⟨c,hc,height⟩ := sixfold_commonParent_height K
  let C := 2*c*A^(5/3:ℝ)
  refine ⟨C,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc)
    (Real.one_le_rpow hA (by norm_num)),?_⟩
  intro F B H hB hH short S props W member ⟨P,rP,van,inc⟩
  refine ⟨P,rP,van,inc,?_⟩
  intro V hV sub
  by_contra ne
  obtain ⟨rw₄,jW,μW,p,hp,out⟩ := props W member
  obtain ⟨rv,_,μV,_⟩ := props V hV
  have hpH := zero_lt_one.trans_le hH
  have hpB := zero_lt_one.trans_le hB
  obtain ⟨rk,desc,inside,bound⟩ := height W V P rw₄ rv ne rP inc sub _ (Real.one_le_rpow hH (by norm_num)) μW μV
  apply out
  refine ⟨rationalPart P,rk,bound.trans ?_,fun z hz ↦ van z (desc ▸ hz),inside hp⟩
  calc
    c*planeHeight W*H^(2/3:ℝ) ≤ c*(2*H)*H^(2/3:ℝ) := by gcongr
    _ = 2*c*H^(5/3:ℝ) := by rw [show (5/3:ℝ) = 1+2/3 by norm_num,Real.rpow_add hpH,Real.rpow_one]; ring
    _ ≤ 2*c*(A*B^(4/7:ℝ))^(5/3:ℝ) := by gcongr
    _ = C*B^(20/21:ℝ) := by rw [Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg hpB.le _),
      ← Real.rpow_mul hpB.le,show (4/7:ℝ)*(5/3) = 20/21 by norm_num]; dsimp only [C]; ring
    _ ≤ C*B := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hB
      (by norm_num : (20/21:ℝ) ≤ 1)).trans_eq (Real.rpow_one B)) (by dsimp [C]; positivity)

end DimensionGrowth
