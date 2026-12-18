/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.SortedWeightRows
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavySingularSpace
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightTwoHeavySection
public import DimensionGrowth.Sharp.SmallSpace
public import DimensionGrowth.Sharp.TenLight
public import DimensionGrowth.Sharp.StrictProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightInvariantFiveRows
import Mathlib.Tactic

/-! Exact endpoint. Adapted from EightWeightTwoHeavySection. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel

theorem singularOfWeight {K : Type} [Field K] [NumberField K] {n m : ℕ} (hm : m<8)
    {F : Poly K n} {G : Poly K 8} {w : Vec ℝ 8} (L : Vec K n →ₗ[K] Vec K 8) (sur : Function.Surjective L)
    (geo : geoForm 3 F) (values : ∀ x,eval x F=eval (L x) G) (weights : normalWeights G w)
    (high : 1<w (Tuple.sort w 0)+2*w (Tuple.sort w ⟨m,hm⟩)) : ((sortedRows L w m hm).ker:Set _)⊆singularCone F := by
  let t := w (Tuple.sort w ⟨m,hm⟩)
  have g := surjectiveQuotient_geoForm L sur geo values
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  rw [eq,singularCone_surjectivePullback L sur]
  intro x hx
  have supp : supportedAtWeight w t (L x) := sortedWeight_support w (L x) _ fun j hj ↦
    congrFun (show sortedRows L w m hm x=0 from hx) ⟨j.val,hj⟩
  let z := w (Tuple.sort w 0)
  have least (i : Fin 8) : z ≤ w i :=
    ((Tuple.monotone_sort w) (Fin.zero_le ((Tuple.sort w).symm i))).trans_eq
      (congrArg w ((Tuple.sort w).apply_symm_apply i))
  change 1<z+2*t at high
  have small : z ≤ t := least _
  refine ⟨weightedCubic_vanish g.1 weights supp (by linarith only [high,small]),fun j ↦ ?_⟩
  have axis : supportedAtWeight w z (Pi.single j (1:K)) := fun i _ ↦ least i
  simpa only [single_one_dotProduct,gradientAt] using weightedPolar_vanish g.1 weights axis supp (by linarith only [high,small])


def frameKernel {K : Type} [Field K] [NumberField K] (m : ℕ) (hm : m < 8) (b A M : ℝ) : Family K 10 :=
  fun F B ↦ effective F = 8 ∧ singularCodim F 3 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
    ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧
      (∑ i : Fin m, w (Tuple.sort w ⟨i.val,i.isLt.trans hm⟩)) ≤ b ∧
      1 < w (Tuple.sort w 0) + 2 * w (Tuple.sort w ⟨m,hm⟩)

theorem tenKernel (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : m < 8)
    (lo : 4 ≤ m) (hi : m ≤ 6) (b A : ℝ) (hb : 0 ≤ b) (ha : 1 ≤ A)
    (enough : 19/25*b ≤ price (10-m)) : ∃ M ≥ (1:ℝ), sharp K 10 (frameKernel m hm b A M) := by
  obtain ⟨D,du,prices⟩ := sortedRows_ker_price K 10 8 m hm A b ha hb
  obtain ⟨M,mu,bound⟩ := smallSpace K (10-m) (by omega) (by omega) D du
  refine ⟨M,mu,?_⟩
  obtain ⟨c,cp,count⟩ := bound
  refine ⟨c,cp,?_⟩
  rintro F geo B two ⟨eff,cod,ht,free,G,w,⟨L,sur,values,weights,_,box⟩,budget,heavy⟩
  let S := (sortedRows L w m hm).ker
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have ⟨dim,height⟩ := prices F L w sur box budget
  have dimS : finrank K S=10-m := by change finrank K S+m=10 at dim;omega
  have ker : L.ker=kernelSpace F := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro x hx
      apply Submodule.subset_span
      change polar F x=0
      rw [eq,polar_linearPullback,LinearMap.mem_ker.mp hx,show polar G 0=0 by simp [polar],map_zero]
    have dk := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dk
    have de : effective F+finrank K (kernelSpace F)=10 := by
      rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq];exact (vertex_kernel_rank F).2
    omega
  have inside : kernelSpace F≤S := by
    rw [←ker];intro v hv;funext i
    change L v _=0;rw [LinearMap.mem_ker.mp hv];rfl
  have bo : 1≤B := by linarith
  have coeff : coeffHeight F≤B := ht.trans ((Real.rpow_le_rpow_of_exponent_le bo
    (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have pay : (coeffHeight F)^b ≤ B^(price (10-m)) :=
    (Real.rpow_le_rpow (Height.mulHeight_pos _).le ht hb).trans
      (((Real.rpow_mul (by linarith : 0≤B) ..).symm).le.trans (Real.rpow_le_rpow_of_exponent_le bo enough))
  exact count F geo B two ⟨eff,cod,coeff,free,S,dimS,inside,
    singularOfWeight hm L sur geo values weights heavy,
    height.trans (mul_le_mul_of_nonneg_left pay (zero_le_one.trans du))⟩

theorem tenInvariant (K : Type) [Field K] [NumberField K] (A : ℝ) (ha : 1 ≤ A) :
    ∃ M ≥ (1:ℝ), sharp K 10 (fun F B ↦ singularCodim F 3 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F (M*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧
      1 < 2*w (Tuple.sort w 1)+w (Tuple.sort w 5) ∧ (∑ i : Fin 5,w (Tuple.sort w (i.castAdd 3)))≤2) := by
  obtain ⟨D,du,prices⟩ := eightWeight_invariantFiveRows K A ha
  obtain ⟨M,mu,bound⟩ := SharpPlane.smallProjective K 10 D (1/100) du (by norm_num) (by norm_num) (by decide)
  obtain ⟨c,cp,count⟩ := bound
  refine ⟨M,mu,c,cp,?_⟩
  rintro F geo B two ⟨cod,ht,free,G,w,frame,heavy,budget⟩
  obtain ⟨H,E,inv,dim,height⟩ := prices geo frame heavy budget
  have bo : 1 ≤ B := by linarith
  apply count F geo B two
  refine ⟨notOne cod,ht,free,H,E,inv,by omega,height.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans du))⟩
  rw [dim,← Real.rpow_natCast]
  exact (Real.rpow_le_rpow (Height.mulHeight_pos _).le ht (Nat.cast_nonneg 2)).trans
    (((Real.rpow_mul (zero_le_one.trans bo) ..).symm).le.trans
      (Real.rpow_le_rpow_of_exponent_le bo (by norm_num)))

end DimensionGrowth.SharpKernel
