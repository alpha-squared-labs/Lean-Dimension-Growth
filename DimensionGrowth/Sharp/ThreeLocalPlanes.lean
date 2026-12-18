/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneModels
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyBaseReduction
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilDivisorGrid

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneCount
public import DimensionGrowth.Sharp.ThreeLocalCount
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ThreeHeavyPlaneCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpHeavy

def layerPlane (K : Type) [Field K] [NumberField K] (A : ℝ) : Prop :=
  ∀ M ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ) (G : Poly K 7)
    (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7), geoForm 3 F → 2 ≤ B → effective F = 7 →
    ¬singularCodim F 1 → coeffHeight F < B^(19/25:ℝ) → fivefoldHeavyFrame A F B G w L →
    w (Tuple.sort w 3) ≤ 1/2 → ∃ e : K, slopeBound (threeHeavyBaseMap L (Tuple.sort w))
      (zeroBox F (M*B)) (M*B) C e

theorem localPlanes {K : Type} [Field K] [NumberField K]
    (A : ℝ) (hA : 1 ≤ A) (full : fourCoordinateDivisorEstimate K) :
    layerPlane K A := by
  obtain ⟨P,hP,models⟩ := threeHeavy_originalPlaneDivisors K A hA
  obtain ⟨D,hD,cap⟩ := constant_times_power_bound (A*A) 2
  let E := max P D
  have he : 1 ≤ E := hP.trans (le_max_left ..)
  intro M hM
  let η : ℝ := 1/100
  have hη : 0 < η := by norm_num [η]
  obtain ⟨c,hc,small⟩ := pencilDivisorGrid K E η he hη
  obtain ⟨g,hg,large⟩ := full E he η hη
  let C := max (c*A^3) g
  have ap := zero_lt_one.trans_le hA
  have cp : 0 < C := hg.trans_le (le_max_right ..)
  refine ⟨C,cp,?_⟩
  intro F B G w L geo hB rank _ low frame mid
  let σ := Tuple.sort w
  let Z := threeHeavyBaseMap L σ
  let R := M*B
  let Y := Z '' zeroBox F R
  let U := integralBoxSpan (LinearMap.ker Z) (2^finrank ℚ K*R^(99/100:ℝ))
  let a := finrank K U
  let J := planeHeight U
  have ju : 1 ≤ J := Height.one_le_mulHeight _
  have bu : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bu
  have leR : B ≤ R := le_mul_of_one_le_left bp.le hM
  have hR := hB.trans leR
  have ru := bu.trans leR
  have rp := zero_lt_one.trans_le ru
  have height : coeffHeight F ≤ R := low.le.trans (((Real.rpow_le_rpow_of_exponent_le bu
    (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B)).trans leR)
  obtain ⟨sur,values,weights,_,bounds,_,_,_,cases⟩ := frame
  have geoG := surjectiveQuotient_geoForm L sur geo values
  have rankG := (surjectiveQuotient_effective L sur values).symm.trans rank
  obtain ⟨_,_,binary⟩ := cases.resolve_right (fun four ↦ (not_lt_of_ge mid) four.1)
  obtain ⟨e,planes⟩ := models F G w L R hR height geoG.1 rankG binary sur values weights bounds
  have H : 1 ≤ A*coeffHeight F := one_le_mul_of_one_le_of_one_le hA (Height.one_le_mulHeight _)
  let W := A*R*(A*coeffHeight F)^(1/2:ℝ)
  have nonneg : 0 ≤ (1/2:ℝ) := by norm_num
  have wu : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA ru) (Real.one_le_rpow H nonneg)
  have whole : A*R*(A*coeffHeight F) ≤ R^E := calc
    _ ≤ A*R*(A*R) := by gcongr
    _ = (A*A)*R^2 := by ring
    _ ≤ R^D := (Real.rpow_two R) ▸ cap R hR
    _ ≤ R^E := Real.rpow_le_rpow_of_exponent_le ru (le_max_right ..)
  have huge : W ≤ R^E := (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le H
    (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) (by positivity)).trans whole
  have raw (y) (hy : y ∈ Y) (i : Fin 4) : integralWidth (y i) W := by
    obtain ⟨x,hx,rfl⟩ := hy
    have b := bounds R ru ⟨x,hx.1,rfl⟩ (σ (i.castAdd 3))
    have pos : i.castAdd 3 ≤ (3:Fin 7) := by change i.val ≤ 3; omega
    have wi := (Tuple.monotone_sort w pos).trans mid
    exact ⟨b.1,fun v ↦ (b.2 v).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le H wi) (by positivity))⟩
  have onto : Function.Surjective Z := by
    intro v
    obtain ⟨x,hx⟩ := sur ((Fin.append v (0 : Vec K 3)) ∘ σ.symm)
    exact ⟨x,funext fun i ↦ by simp [Z,threeHeavyBaseMap,hx]⟩
  have kd := Z.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at kd
  have five : finrank K (LinearMap.ker Z) = 5 := by omega
  have sub : U ≤ LinearMap.ker Z := integralBoxSpan_le ..
  refine ⟨e,?_⟩
  intro t away
  let S := pencilSlopeSlice Y t
  change CardBound S (C*R^(174/25-99/100*(a:ℝ))*J)
  by_cases empty : S = ∅
  · rw [empty]
    refine ⟨Set.finite_empty,?_⟩
    simp only [Set.ncard_empty,Nat.cast_zero]
    positivity
  have data := planes t away (Set.ne_empty_iff_nonempty.mp empty)
  obtain ⟨Q,d,deg,hom,nq,coeff,div⟩ := data
  have coef (m) (hm : m ∈ Q.support) := (coeff m hm).mono
    (Real.rpow_le_rpow_of_exponent_le ru (show P ≤ E from le_max_left ..))
  by_cases side : a ≤ 4
  · have count := small R W hR wu huge 1 t Q d one_ne_zero
      ⟨isIntegral_one,fun v ↦ by simpa using Real.one_le_rpow ru (zero_le_one.trans he)⟩
      nq hom deg coef S (fun y hy ↦ ⟨fun i ↦ raw y hy.1 i.succ,hy.2.1,hy.2.2,by simpa using div y hy⟩)
    have lowR : coeffHeight F ≤ R^(19/25:ℝ) := low.le.trans (Real.rpow_le_rpow bp.le leR (by norm_num))
    have budget : W^2 ≤ A^3*R^(69/25:ℝ) := calc
      _ = A^3*R^2*coeffHeight F := by
        dsimp only [W]
        rw [mul_pow,← Real.rpow_natCast (x := (A*coeffHeight F)^(1/2:ℝ)),← Real.rpow_mul (zero_le_one.trans H)]
        norm_num; ring
      _ ≤ A^3*R^2*R^(19/25:ℝ) := by gcongr
      _ = _ := by rw [show (69/25:ℝ) = 2+19/25 by norm_num,Real.rpow_add rp,Real.rpow_two]; ring
    have fit : 69/25+η ≤ 174/25-99/100*(a:ℝ) := by
      have h : (a:ℝ) ≤ 4 := by exact_mod_cast side
      dsimp [η]; linarith
    apply count.weaken
    calc
      _ ≤ c*R^η*(A^3*R^(69/25:ℝ)) := mul_le_mul_of_nonneg_left budget (by positivity)
      _ = (c*A^3)*R^(69/25+η) := by rw [Real.rpow_add rp]; ring
      _ ≤ C*R^(174/25-99/100*(a:ℝ)) := mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le ru fit)
        (Real.rpow_nonneg rp.le _) cp.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ju
  · have capRank : a ≤ 5 := (Submodule.finrank_mono sub).trans_eq five
    have eq : a = 5 := by omega
    have same := Submodule.eq_of_le_of_finrank_le sub (show finrank K (LinearMap.ker Z) ≤ finrank K U from five ▸ eq.ge)
    have rows : Z '' integralBox K 9 1 ⊆ rectBox (fun _ ↦ R^E) := by
      rintro _ ⟨x,hx,rfl⟩ i
      have b := bounds 1 le_rfl ⟨x,hx,rfl⟩ (σ (i.castAdd 3))
      have factor : (A*coeffHeight F)^(w (σ (i.castAdd 3))) ≤ A*coeffHeight F :=
        (Real.rpow_le_rpow_of_exponent_le H (weights.1 _).2).trans_eq (Real.rpow_one _)
      exact ⟨b.1,fun v ↦ (b.2 v).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left ru ap.le) factor (Real.rpow_nonneg (zero_le_one.trans H) _) (by positivity)).trans whole)⟩
    have count := large R hR Z onto rows Y t (by rintro _ ⟨x,hx,rfl⟩; exact ⟨x,hx.1,rfl⟩)
      ⟨Q,d,deg,hom,nq,coef,div⟩
    change CardBound S (g*R^(2+η)*planeHeight (LinearMap.ker Z)) at count
    apply count.weaken
    dsimp only [J]
    rw [same,eq]
    norm_num [η]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show g ≤ C from le_max_right ..)
      (Real.rpow_nonneg rp.le _)) (Height.mulHeight_pos _).le

end DimensionGrowth.SharpHeavy
