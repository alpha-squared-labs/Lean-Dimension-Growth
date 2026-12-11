/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.DivisibilityResultant
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.DivisibilityFibres
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Data.Nat.Choose.Bounds

/-! The rectangular divisibility estimate (LIN) over each fixed number field.
The coordinate used for the resultant need only occur in the quadratic. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def integralDivisibilityPoints {K : Type} [Field K] [NumberField K] {s : ℕ}
    (q g : Poly K s) (T : Vec ℝ s) : Set (Vec K s) :=
  {x ∈ rectBox T | eval x q ≠ 0 ∧ IsIntegral ℤ (eval x g / eval x q)}

private theorem formEval_boundedHouse {K : Type} [Field K] [NumberField K] {m e : ℕ}
    {F : Poly K m} (hom : F.IsHomogeneous e) (degree : e ≤ 3)
    {H : ℝ} (unit : 1 ≤ H) (coeff : ∀ u ∈ F.support, HouseBound (F.coeff u) H)
    (x : Vec K m) (size : ∀ i, HouseBound (x i) H) :
    HouseBound (eval x F) ((2:ℝ)^(m+3)*H^4) := by
  have hp := zero_le_one.trans unit
  apply (homogeneousEval_house hom hp (pow_nonneg hp e) coeff x size).mono
  have choose : (m+e-1).choose e ≤ 2^(m+3) := (Nat.choose_le_two_pow ..).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul (by exact_mod_cast choose) (pow_le_pow_right₀ unit (by omega)) (pow_nonneg hp _) (by positivity)

private theorem specializedCoefficients_boundedHouse {K : Type} [Field K] [NumberField K] {n e : ℕ}
    {P : Poly K (n+1)} (hom : P.IsHomogeneous e) (degree : e ≤ 3) {H : ℝ} (unit : 1 ≤ H)
    (coeff : largeCoefficients P H) (y : Vec K n) (size : ∀ i, HouseBound (y i) H) (j : ℕ) :
    HouseBound ((((finSuccEquiv K n P).map (eval y)).coeff j)) ((2:ℝ)^(n+3)*H^4) := by
  rw [Polynomial.coeff_map]
  by_cases fits : j ≤ e
  · apply formEval_boundedHouse (hom.finSuccEquiv_coeff_isHomogeneous j (e-j) (by omega)) (by omega) unit _ y size
    intro u hu
    rw [finSuccEquiv_coeff_coeff]
    exact HouseBound.of_width (coeff _ (mem_support_coeff_finSuccEquiv.mp hu)) unit
  · have d := (degreeOf_le_totalDegree P 0).trans hom.totalDegree_le
    rw [← natDegree_finSuccEquiv] at d
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (finSuccEquiv K n P).natDegree < j),map_zero]
    exact ⟨isIntegral_zero ..,fun v ↦ by rw [map_zero]; positivity⟩

private theorem firstCoordinateDivisibility (K : Type) [Field K] [NumberField K] (n : ℕ)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (q g : Poly K (n+1)) (B : ℝ) (T : Vec ℝ (n+1)), 2 ≤ B →
      q.IsHomogeneous 2 → 0 < q.degreeOf 0 → g.IsHomogeneous 3 → IsRelPrime q g →
      largeCoefficients q (B^A) → largeCoefficients g (B^A) → (∀ i, B ≤ T i ∧ T i ≤ B^A) →
      CardBound (integralDivisibilityPoints q g T) (C*B^(η-1)*∏ i, T i) := by
  obtain ⟨P,hP,cap⟩ := constant_times_power_bound ((2:ℝ)^(n+4)) (A*4)
  obtain ⟨c,hc,fibres⟩ := univariateDivisibilityFibre K 3 P η hP hη
  obtain ⟨D,hD,grid⟩ := rectangularFibre_count K n ((2*3+1)*3)
  let M := max 1 c
  have hM : 1 ≤ M := le_max_left ..
  refine ⟨D*M,mul_pos (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hM),?_⟩
  intro q g B T hB hq varies hg cop cq cg widths
  let S := integralDivisibilityPoints q g T
  let Q := finSuccEquiv K n q
  let G := finSuccEquiv K n g
  let H := B^A
  have bp : 0 < B := by linarith
  have bo : 1 ≤ B := by linarith
  have unit : 1 ≤ H := Real.one_le_rpow bo (zero_le_one.trans hA)
  have bound : (2:ℝ)^(n+4)*H^4 ≤ B^P := by
    simpa only [H,Real.rpow_mul bp.le,Real.rpow_ofNat] using cap B hB
  have small : (2:ℝ)^(n+3)*H^4 ≤ B^P := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n+3 ≤ n+4)) (by positivity)).trans bound
  have house {t : K} {i} (ht : integralWidth t (T i)) : HouseBound t H :=
    HouseBound.of_width ⟨ht.1,fun v ↦ (ht.2 v).trans (widths i).2⟩ unit
  have qdeg : Q.natDegree ≤ 3 := (natDegree_finSuccEquiv q).le.trans
    ((degreeOf_le_totalDegree q 0).trans (hq.totalDegree_le.trans (by decide)))
  have gdeg : G.natDegree ≤ 3 := (natDegree_finSuccEquiv g).le.trans ((degreeOf_le_totalDegree g 0).trans hg.totalDegree_le)
  obtain ⟨E,nz,degree,cert⟩ := divisibilityFibre_certificate q g (hq.totalDegree_le.trans (by decide : 2 ≤ 3))
    hg.totalDegree_le varies cop
  have fibre (y) (hy : y ∈ rectBox (T ∘ Fin.succ)) (regular : eval y E ≠ 0) :
      CardBound {t : K | Fin.cons t y ∈ S} (M*B^η) := by
    have hY (i) := house (i := i.succ) (hy i)
    obtain ⟨positive,resultant⟩ := cert y regular
    have deg : 0 < (Q.map (eval y)).natDegree := positive ▸ (natDegree_finSuccEquiv q).symm ▸ varies
    have b := fibres B hB (Q.map (eval y)) (G.map (eval y)) Q.natDegree G.natDegree deg
      positive.le (Polynomial.natDegree_map_le ..) qdeg gdeg resultant
      (fun j ↦ (specializedCoefficients_boundedHouse hq (by decide) unit cq y hY j).mono small)
      (fun j ↦ (specializedCoefficients_boundedHouse hg (by decide) unit cg y hY j).mono small)
    apply (b.weaken (mul_le_mul_of_nonneg_right (le_max_right 1 c) (Real.rpow_nonneg bp.le _))).subset
    intro t ht
    change Fin.cons t y ∈ integralDivisibilityPoints q g T at ht
    have qvalue := eval_eq_eval_mv_eval' y t q
    have gvalue := eval_eq_eval_mv_eval' y t g
    change eval (Fin.cons t y) q = (Q.map (eval y)).eval t at qvalue
    change eval (Fin.cons t y) g = (G.map (eval y)).eval t at gvalue
    have size := formEval_boundedHouse hq (by decide) unit (fun u hu ↦ HouseBound.of_width (cq u hu) unit)
      (Fin.cons t y) (fun i ↦ house (ht.1 i))
    refine ⟨(ht.1 0).1, qvalue ▸ ht.2.1, ?_, ?_⟩
    · rw [← qvalue]
      exact size.mono bound
    · rw [← qvalue,← gvalue]
      exact ht.2.2
  have vunit := one_le_mul_of_one_le_of_one_le hM (Real.one_le_rpow bo hη.le)
  apply (grid S T B (M*B^η) bo vunit (fun i ↦ (widths i).1) (fun _ h ↦ h.1) E nz degree fibre).weaken
  apply le_of_eq
  rw [Real.rpow_sub bp,Real.rpow_one]
  ring

private theorem largeCoefficients_rename {K : Type} [Field K] [NumberField K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {F : Poly K n} {H : ℝ} (size : largeCoefficients F H) :
    largeCoefficients (rename σ F) H := by
  intro a ha
  obtain ⟨u,rfl,hu⟩ := coeff_rename_ne_zero σ F a (mem_support_iff.mp ha)
  rw [coeff_rename_mapDomain σ σ.injective]
  exact size _ (mem_support_iff.mpr hu)

/-- Over every fixed number field a nonconstant quadratic denominator
saves at least one factor B in the original rectangular box, including
quadratics with only mixed terms. -/
theorem rectangularDivisibility (K : Type) [Field K] [NumberField K] (s : ℕ) (A η : ℝ)
    (hs : 1 ≤ s) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (q g : Poly K s) (B : ℝ) (T : Vec ℝ s), 2 ≤ B →
      q.IsHomogeneous 2 → q ≠ 0 → g.IsHomogeneous 3 → IsRelPrime q g →
      largeCoefficients q (B^A) → largeCoefficients g (B^A) → (∀ i, B ≤ T i ∧ T i ≤ B^A) →
      CardBound (integralDivisibilityPoints q g T) (C*B^(η-1)*∏ i, T i) := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, s = n+1 := ⟨s-1,by omega⟩
  obtain ⟨C,hC,count⟩ := firstCoordinateDivisibility K n A η hA hη
  refine ⟨C,hC,?_⟩
  intro q g B T hB hq nz hg cop cq cg widths
  have active : q.vars.Nonempty := Finset.ne_empty_iff_nonempty.mp (fun h ↦ by
    have eq := vars_eq_empty_iff_eq_C.mp h
    have d := hq.totalDegree nz
    rw [eq,totalDegree_C] at d
    omega)
  obtain ⟨i,hi⟩ := active
  let σ := Equiv.swap i (0 : Fin (n+1))
  let e := renameEquiv K σ
  have move : σ i = 0 := Equiv.swap_apply_left ..
  have varies : 0 < (e q).degreeOf 0 := by
    rw [← move,renameEquiv_apply,degreeOf_rename_of_injective σ.injective]
    exact Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)
  have b := count (e q) (e g) B (T ∘ σ.symm) hB hq.rename_isHomogeneous varies hg.rename_isHomogeneous
    (isRelPrime_equiv e.toRingEquiv cop) (largeCoefficients_rename σ cq) (largeCoefficients_rename σ cg)
    (fun j ↦ widths _)
  let perm (x : Vec K (n+1)) := x ∘ σ.symm
  have values (F : Poly K (n+1)) (x : Vec K (n+1)) : eval (perm x) (e F) = eval x F := by
    change eval (x ∘ σ.symm) (rename σ F) = _
    simp [eval_rename,Function.comp_def]
  have maps : Set.MapsTo perm (integralDivisibilityPoints q g T) (integralDivisibilityPoints (e q) (e g) (T ∘ σ.symm)) := by
    intro x hx
    exact ⟨fun j ↦ hx.1 (σ.symm j),by rw [values]; exact hx.2.1,by rw [values,values]; exact hx.2.2⟩
  have inj : Function.Injective perm := fun x y h ↦ funext fun j ↦ by
    simpa [perm,Function.comp_def] using congrFun h (σ j)
  refine ⟨Set.Finite.of_injOn maps inj.injOn b.1,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn perm maps inj.injOn b.1)).trans ?_⟩
  simpa only [Function.comp_apply,Equiv.prod_comp] using b.2

theorem resultantCount : Claim.resultantCount := by
  intro K _ _ s A η hs hA hη
  obtain ⟨C,_,count⟩ := rectangularDivisibility K s A η hs hA hη
  refine ⟨C,?_⟩
  intro q g B T hB hq nz hg cop cq cg widths
  exact (count q g B T hB hq nz hg cop cq cg widths).subset (fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩)

end DimensionGrowth
