/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Counting a cubic linear in its first variable without assuming a
height bound on its coefficients. The exceptional equation is retained
for counting its pullback in the original coordinates. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem linearCubicBoxOffIntersection (lin : Claim.resultantCount)
    (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 1 ≤ m) (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K (m+1)) (T : Vec ℝ (m+1)) (B : ℝ), geoForm 3 F →
      F.degreeOf 0 = 1 → 2 ≤ B → (∀ i, B ≤ T i ∧ T i ≤ B^A) →
      ∃ E : Poly K (m+1), E.totalDegree ≤ 3 ∧ ¬geometric F ∣ geometric E ∧
        CardBound {x ∈ rectBox T | eval x F = 0 ∧ eval x E ≠ 0} (C*B^(η-1)*∏ i : Fin m, T i.succ) := by
  classical
  let t := ((m+1)+3-1).choose 3
  obtain ⟨D,hD,reconstruct⟩ := polynomialRelation_or_reconstruction K (m+1) 3 t
  obtain ⟨J,_,height⟩ := constant_times_power_bound D (A*((3*t:ℕ):ℝ))
  let P := max J A
  have hP : 1 ≤ P := hA.trans (le_max_right ..)
  obtain ⟨c,divisibility⟩ := lin K m P η hm hP hη
  refine ⟨max 1 c,le_max_left ..,?_⟩
  intro F T B geo degree hB widths
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have scale := Real.one_le_rpow bo (zero_le_one.trans hA)
  have larger : B^A ≤ B^P := Real.rpow_le_rpow_of_exponent_le bo (le_max_right ..)
  have sides (i) := (widths i).2.trans larger
  have square (x : Vec K (m+1)) (inside : x ∈ rectBox T) : x ∈ integralBox K (m+1) (B^A) :=
    ⟨fun i ↦ (inside i).1,fun i v ↦ ((inside i).2 v).trans (widths i).2⟩
  have zeroOrModel := reconstruct (B^A) scale F geo.irreducible.ne_zero geo.1.totalDegree_le
    ((Nat.sub_le ..).trans (homogeneousSupport_card geo.1))
  rcases zeroOrModel with ⟨E,dE,proper,vanish⟩ | ⟨s,ns,coeff⟩
  · refine ⟨E,dE.trans geo.1.totalDegree_le,proper,?_⟩
    have empty : {x ∈ rectBox T | eval x F = 0 ∧ eval x E ≠ 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx.2.2 (vanish x ⟨square x hx.1,hx.2.1⟩)
    rw [empty]
    refine ⟨Set.finite_empty,?_⟩
    simp only [Set.ncard_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left ..)) (Real.rpow_nonneg bp.le _))
      (Finset.prod_nonneg fun i _ ↦ bp.le.trans (widths i.succ).1)
  have bounded : largeCoefficients (s • F) (B^P) := by
    have cap : D*(B^A)^(3*t) ≤ B^P := by
      rw [← Real.rpow_natCast (x := B^A),← Real.rpow_mul bp.le]
      exact (height B hB).trans (Real.rpow_le_rpow_of_exponent_le bo (le_max_left ..))
    exact fun u hu ↦ ⟨(coeff u hu).1,fun v ↦ ((coeff u hu).2 v).trans cap⟩
  obtain ⟨q,g,hq,nq,hg,cop,cq,cg,values⟩ := linearCubicCoefficients F geo.1 geo.irreducible degree s ns bounded
  let E := rename (Fin.succ : Fin m → Fin (m+1)) q
  have hh : E.IsHomogeneous 2 := hq.rename_isHomogeneous
  have nz : E ≠ 0 := fun z ↦ nq ((rename_eq_zero_iff_of_injective q (Fin.succ_injective m)).mp z)
  let ι := algebraMap K (Alg K)
  have geoE : geometric E ≠ 0 := fun z ↦ nz (MvPolynomial.map_injective ι ι.injective (z.trans (map_zero _).symm))
  have proper : ¬geometric F ∣ geometric E := by
    intro div
    have d := totalDegree_le_of_dvd_of_isDomain div geoE
    have dF := (geo.1.map ι).totalDegree geo.2.ne_zero
    have dE := (hh.map ι).totalDegree geoE
    change (geometric F).totalDegree = 3 at dF
    change (geometric E).totalDegree = 2 at dE
    omega
  refine ⟨E,hh.totalDegree_le.trans (by decide),proper,?_⟩
  have count := divisibility q g B (T ∘ Fin.succ) hB hq nq hg cop cq cg (fun i ↦ ⟨(widths i.succ).1,sides _⟩)
  let S := {x ∈ rectBox T | eval x F = 0 ∧ eval x E ≠ 0}
  have denominator (x) (hx : x ∈ S) : eval (Fin.tail x) q ≠ 0 := by
    simpa only [E,eval_rename,Fin.tail_def,Function.comp_def] using hx.2.2
  have head (x) (hx : x ∈ S) : eval (Fin.tail x) g / eval (Fin.tail x) q = -(x 0) := by
    apply (div_eq_iff (denominator x hx)).mpr
    have val := values x
    rw [hx.2.1,mul_zero] at val
    linear_combination -val
  have maps (x) (hx : x ∈ S) :
      Fin.tail x ∈ {y ∈ rectBox (T ∘ Fin.succ) | eval y q ≠ 0 ∧ integralWidth (eval y g / eval y q) (B^P)} := by
    refine ⟨fun i ↦ hx.1 i.succ,denominator x hx,?_⟩
    rw [head x hx]
    refine ⟨(hx.1 0).1.neg,fun v ↦ ?_⟩
    change v.val (-_) ^ _ ≤ _
    rw [v.val.map_neg]
    exact ((hx.1 0).2 v).trans (sides 0)
  have injective : S.InjOn Fin.tail := by
    intro x hx y hy eq
    have e := head x hx
    rw [eq,head y hy] at e
    funext i
    cases i using Fin.cases with
    | zero => exact neg_injective e.symm
    | succ j => exact congrFun eq j
  refine ⟨Set.Finite.of_injOn maps injective count.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn Fin.tail maps injective count.1)).trans (count.2.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))
    (Finset.prod_nonneg fun i _ ↦ bp.le.trans (widths i.succ).1)

/-- The exceptional cut and the product of the remaining widths are in
the original quotient coordinates, for any choice of linear variable. -/
theorem linearCoordinateBoxOffIntersection (lin : Claim.resultantCount)
    (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 1 ≤ m) (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K (m+1)) (p : Fin (m+1)) (T : Vec ℝ (m+1)) (B : ℝ), geoForm 3 F →
      F.degreeOf p = 1 → 2 ≤ B → (∀ i, B ≤ T i ∧ T i ≤ B^A) →
      ∃ E : Poly K (m+1), E.totalDegree ≤ 3 ∧ ¬geometric F ∣ geometric E ∧
        CardBound {x ∈ rectBox T | eval x F = 0 ∧ eval x E ≠ 0}
          (C*B^(η-1)*∏ j ∈ Finset.univ.erase p, T j) := by
  classical
  obtain ⟨C,unit,count⟩ := linearCubicBoxOffIntersection lin K m hm A η hA hη
  refine ⟨C,unit,?_⟩
  intro F p T B geo degree hB sides
  let σ := Equiv.swap p (0 : Fin (m+1))
  let e := renameEquiv K σ
  let f := renameEquiv (Alg K) σ
  have base (P : Poly K (m+1)) : geometric (e P) = f (geometric P) :=
    map_rename _ _ _
  have moved : σ p = 0 := Equiv.swap_apply_left ..
  have origin : σ.symm 0 = p := σ.symm_apply_eq.mpr moved.symm
  have gf : geoForm 3 (e F) := ⟨geo.1.rename_isHomogeneous,
    base F ▸ (MulEquiv.irreducible_iff f.toMulEquiv).mpr geo.2⟩
  have first : (e F).degreeOf 0 = 1 := by
    rw [← moved,renameEquiv_apply,degreeOf_rename_of_injective σ.injective,degree]
  obtain ⟨E,dE,proper,openCount⟩ := count (e F) (T ∘ σ.symm) B gf first hB (fun j ↦ sides _)
  let H := e.symm E
  have recover : e H = E := e.apply_symm_apply E
  have cop : ¬geometric F ∣ geometric H := by
    intro h
    apply proper
    rw [← recover,base,base]
    exact map_dvd f h
  refine ⟨H,(totalDegree_rename_le σ.symm E).trans dE,cop,?_⟩
  let perm (x : Vec K (m+1)) := x ∘ σ.symm
  have val (P : Poly K (m+1)) (x : Vec K (m+1)) : eval (perm x) (e P) = eval x P := by
    change eval (x ∘ σ.symm) (rename σ P) = _
    simp [eval_rename,Function.comp_def]
  have maps : Set.MapsTo perm {x ∈ rectBox T | eval x F = 0 ∧ eval x H ≠ 0}
      {y ∈ rectBox (T ∘ σ.symm) | eval y (e F) = 0 ∧ eval y E ≠ 0} := by
    intro x hx
    exact ⟨fun j ↦ hx.1 _,(val F x).trans hx.2.1,fun z ↦ hx.2.2 ((val H x).symm.trans (recover ▸ z))⟩
  have inj : Function.Injective perm := fun x y h ↦ funext fun j ↦ by
    simpa [perm,Function.comp_def] using congrFun h (σ j)
  have widthProduct : (∏ i : Fin m, T (σ.symm i.succ)) = ∏ j ∈ Finset.univ.erase p, T j := by
    have pos : 0 < T p := (by linarith : 0 < B).trans_le (sides p).1
    apply mul_left_cancel₀ pos.ne'
    calc
      T p * (∏ i : Fin m, T (σ.symm i.succ)) = ∏ j, T (σ.symm j) := by
        rw [Fin.prod_univ_succ,origin]
      _ = ∏ j, T j := Equiv.prod_comp σ.symm T
      _ = _ := by rw [mul_comm,Finset.prod_erase_mul _ _ (Finset.mem_univ p)]
  refine ⟨Set.Finite.of_injOn maps inj.injOn openCount.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn perm maps inj.injOn openCount.1)).trans ?_⟩
  simpa only [Function.comp_apply,widthProduct] using openCount.2

end DimensionGrowth
