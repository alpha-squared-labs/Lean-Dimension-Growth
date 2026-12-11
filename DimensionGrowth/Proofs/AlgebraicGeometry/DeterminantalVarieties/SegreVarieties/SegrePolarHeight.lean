/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegrePolarLocal
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputHeight

/-! Relative height of the four-normal kernel times that of the full
eight-row kernel. The place estimates have cost one away from infinity,
so their product is uniform in the field after taking absolute heights. -/
public noncomputable section
open Matrix MvPolynomial Module Height
namespace DimensionGrowth.SegrePolar

theorem frame_fieldHeight (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (k : Type) [Field k] [NumberField k] (F : Poly k n)
      (W U : Matrix (Fin 4) (Fin n) k), F.IsHomogeneous 3 →
      Function.Surjective W.mulVec → Function.Surjective (fromRows W U).mulVec →
      (∀ v, W *ᵥ v=0 → ∀ x y,first (W *ᵥ y)=0 →
        x ⬝ᵥ hessian F v *ᵥ y=outer (first (W *ᵥ x)) (last (W *ᵥ y)) ⬝ᵥ (U *ᵥ v)) →
      planeHeight W.mulVecLin.ker * planeHeight (fromRows W U).mulVecLin.ker ≤
        C^finrank ℚ k * coeffHeight F^4 := by
  classical
  obtain ⟨h,hh,samples⟩ := rationalHessianSamples_height (fun t : Fin n × Fin n × Fin n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  let m := (40320:ℝ)^9
  have hm : 1≤m := one_le_pow₀ (by norm_num)
  refine ⟨m*h^4,one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hh),?_⟩
  intro k _ _ F W U hom sur onto values
  let P := fromRows W U
  have independent {ι : Type} [Fintype ι] (A : Matrix ι (Fin n) k) (sur : Function.Surjective A.mulVec) :
      LinearIndependent k A.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,A.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  obtain ⟨j,nj⟩ := some_minor_ne_zero W (independent W sur)
  obtain ⟨d,nd⟩ := some_minor_ne_zero P (independent P onto)
  have nw : rowMinor W≠0 := fun h ↦ nj (congrFun h j)
  have np : rowMinor P≠0 := fun h ↦ nd (congrFun h d)
  let _ : Nonempty (Fin n) := ⟨j 0⟩
  let T (s : Fin n × Fin n × Fin n) := hessian F (Pi.single s.1 1) s.2.1 s.2.2
  let product (a : (Fin 4 → Fin n) × (Fin 4 ⊕ Fin 4 → Fin n)) := rowMinor W a.1 * rowMinor P a.2
  have loc (v : AbsoluteValue k ℝ) {c : ℝ} (one : 1≤c) (cost : IsNonarchimedean v ∨ 40320≤c)
      (i : Fin 4 → Fin n) (b : Fin 4 ⊕ Fin 4 → Fin n) :
      v (product (i,b)) ≤ c^9*(⨆ t,v (T t))^4 := by
    let a := ⨆ i,v (rowMinor W i)
    obtain ⟨q,hq⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (rowMinor W i))
    have apos : 0<a := (v.pos nj).trans_le (Finite.le_ciSup (fun i ↦ v (rowMinor W i)) j)
    have raw := mixedRows_local hom W U sur nw values v one cost q b
    change v (rowMinor W q)^2 * v (rowMinor P b) ≤ c^9*a*(⨆ s,v (T s))^4 at raw
    change v (rowMinor W q)=a at hq
    rw [hq] at raw
    have atMax : a*v (rowMinor P b)≤c^9*(⨆ s,v (T s))^4 := by
      apply le_of_mul_le_mul_left _ apos
      calc
        a*(a*v (rowMinor P b)) = a^2*v (rowMinor P b) := by ring
        _ ≤ _ := raw
        _ = _ := by ring
    change v (rowMinor W i*rowMinor P b)≤_
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (Finite.le_ciSup (fun i ↦ v (rowMinor W i)) i) (v.nonneg _)).trans atMax
  have nt : T ≠ 0 := by
    intro zero
    let v := (Classical.arbitrary (NumberField.InfinitePlace k)).val
    have z := loc v (by norm_num : (1:ℝ)≤40320) (Or.inr le_rfl) j d
    simp only [zero,Pi.zero_apply,map_zero,ciSup_const,zero_pow (by decide : 4≠0),mul_zero] at z
    exact (v.pos (mul_ne_zero nj nd)).not_ge z
  obtain ⟨t,ht⟩ := Function.ne_iff.mp nt
  have nt4 : T^4≠0 := fun h ↦ pow_ne_zero 4 ht (congrFun h t)
  have all (v : AbsoluteValue k ℝ) {c : ℝ} (one : 1≤c) (cost : IsNonarchimedean v ∨ 40320≤c)
      (i) : v (product i)≤c^9*(⨆ t,v ((T^4) t)) := by
    obtain ⟨q,hq⟩ := exists_eq_ciSup_of_finite (f:=fun t ↦ v (T t))
    have z := loc v one cost i.1 i.2
    rw [←hq,←map_pow] at z
    exact z.trans (mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun t ↦ v ((T^4) t)) q)
      (pow_nonneg (zero_le_one.trans one) _))
  have estimate := height_of_placeBounds product nt4 hm (fun v i ↦ all v (by norm_num) (Or.inr le_rfl) i)
    (fun v hv i ↦ by simpa only [one_pow,one_mul] using all v le_rfl (Or.inl hv) i)
  rw [show product=_ from rfl,mulHeight_fun_mul_eq nw np,mulHeight_pow,NumberField.totalWeight_eq_finrank] at estimate
  rw [commonKernel_planeHeight W (independent W sur),sumRows_kernelHeight _ onto]
  have tensor : mulHeight T ≤ h^finrank ℚ k * coeffHeight F := by
    simpa only [T,map_coordinateAxis] using samples k F hom.totalDegree_le
  calc
    _ ≤ m^finrank ℚ k * mulHeight T^4 := estimate
    _ ≤ m^finrank ℚ k * (h^finrank ℚ k * coeffHeight F)^4 := by gcongr
    _ = _ := by rw [mul_pow,mul_pow,pow_right_comm h]; ring

end DimensionGrowth.SegrePolar
