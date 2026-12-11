/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Count the fourth frame vector modulo the first three in the original
eight coordinates. Every admissible lift lies on a proper polar cut.
Distinct lifts in one translate give the same four-dimensional subspace. -/

public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth

/-- Integral translates of one vector along an independent short frame.
The cardinality retains a separate factor for each frame width. -/
theorem shortFrame_translates (K : Type) [Field K] [NumberField K] (r : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ (n : ℕ) (z : Fin r → Vec K n) (L : Fin r → ℝ) (T : ℝ),
      LinearIndependent K z → 1 ≤ T → (∀ i, 1 ≤ L i ∧ L i ≤ T) →
      (∀ i, z i ∈ integralBox K n (L i)) → ∀ y ∈ integralBox K n T,
        ∃ shifts : Finset (Vec K n), T^r / (∏ i, L i) ≤ shifts.card ∧
          ∀ x ∈ shifts, x-y ∈ Submodule.span K (Set.range z) ∧ x ∈ integralBox K n (A*T) := by
  classical
  obtain ⟨q,hq,scalars⟩ := integralScalars_lower K
  let k := finrank ℚ K
  let A := ((r:ℝ)+1)^k*q
  refine ⟨A,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg r))) hq,?_⟩
  intro n z L T independent hT widths box y hy
  have pos (i) := zero_lt_one.trans_le (widths i).1
  have qt : 0 ≤ q*T := mul_nonneg (zero_le_one.trans hq) (zero_le_one.trans hT)
  choose S size bound using fun i ↦ scalars (T/L i) ((one_le_div (pos i)).mpr (widths i).2)
  let f := Fintype.linearCombination K z
  let lift (a : Fin r → K) := y+f a
  have inj : Function.Injective lift := fun _ _ h ↦
    (linearIndependent_iff_injective_fintypeLinearCombination.mp independent) (add_left_cancel h)
  refine ⟨(Fintype.piFinset S).image lift,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Fintype.card_piFinset,Nat.cast_prod]
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ ↦ div_nonneg (zero_le_one.trans hT) (pos i).le) (fun i _ ↦ size i)
    simpa only [Finset.prod_div_distrib,Fin.prod_const] using h
  · rintro _ hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have product (i : Fin r) (j : Fin n) : integralWidth (a i*z i j) (q*T) := by
      have coeff := bound i (a i) (Fintype.mem_piFinset.mp ha i)
      refine ⟨coeff.1.mul ((box i).1 j),fun v ↦ ?_⟩
      rw [map_mul,mul_pow]
      exact (mul_le_mul (coeff.2 v) ((box i).2 j v) (by positivity)
        (mul_nonneg (zero_le_one.trans hq) (div_nonneg (zero_le_one.trans hT) (pos i).le))).trans_eq
        (by rw [mul_assoc,div_mul_cancel₀ _ (pos i).ne'])
    have mem : f a ∈ Submodule.span K (Set.range z) := by
      rw [show f a = ∑ i, a i • z i from Fintype.linearCombination_apply ..]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    refine ⟨by simpa only [lift,add_sub_cancel_left] using mem,?_⟩
    let R := (q*T)^((k:ℝ)⁻¹)
    have sumWidth (j : Fin n) : integralWidth (lift a j) (A*T) := by
      have addends := HouseBound.sum_const Finset.univ
        (fun (i : Fin r) _ ↦ houseBound_of_relativeWidth qt (product i j))
      have first := houseBound_of_relativeWidth qt
        (show integralWidth (y j) (q*T) from ⟨hy.1 j, fun v ↦ (hy.2 j v).trans
          (le_mul_of_one_le_left (zero_le_one.trans hT) hq)⟩)
      have h : HouseBound (lift a j) (((r:ℝ)+1)*R) := by
        change HouseBound (y j + f a j) _
        rw [show f a = ∑ i, a i • z i from Fintype.linearCombination_apply ..]
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        refine ⟨first.1.add addends.1,fun v ↦ (v.val.add_le ..).trans ?_⟩
        have s := addends.2 v
        simp only [Finset.card_univ,Fintype.card_fin] at s
        change _ ≤ (r:ℝ)*R at s
        exact (add_le_add (show v (y j) ≤ R from first.2 v) s).trans_eq (by ring)
      have hwidth : integralWidth (lift a j) ((((r:ℝ)+1)*R)^k) := h.relativeWidth
      have powR : R^k = q*T := Real.rpow_inv_natCast_pow qt finrank_pos.ne'
      rw [mul_pow,powR] at hwidth
      simpa only [A,mul_assoc] using hwidth
    exact ⟨fun j ↦ (sumWidth j).1,fun j ↦ (sumWidth j).2⟩

private theorem span_extension_translate {K : Type} [Field K] {n : ℕ}
    (U : Submodule K (Vec K n)) {x y : Vec K n} (h : x-y ∈ U) :
    U ⊔ K ∙ x = U ⊔ K ∙ y := by
  apply le_antisymm
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
    exact (sub_add_cancel x y) ▸ Submodule.add_mem _ (Submodule.mem_sup_left h)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)
    exact (sub_sub_self x y) ▸ Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
      (Submodule.mem_sup_left h)

/-- Uniformly in an independent triple of widths Lᵢ, at most
O_K((∏ Lᵢ) T³) contained three-spaces are generated by adjoining an
integral vector of relative width T. Effective rank six excludes the
possibility that the entire marked plane belongs to the vertex. -/
theorem sixfold_shortPlaneExtensions (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (F : Poly K 8), geoForm 3 F → 6 ≤ effective F →
      ∀ (z : Fin 3 → Vec K 8) (L : Fin 3 → ℝ) (T : ℝ), LinearIndependent K z →
      1 ≤ T → (∀ i, 1 ≤ L i ∧ L i ≤ T) → (∀ i, z i ∈ integralBox K 8 (L i)) →
      let U := Submodule.span K (Set.range z)
      CardBound {W : Submodule K (Vec K 8) | (∀ x ∈ W, eval x F = 0) ∧
        ∃ y ∈ integralBox K 8 T, U ⊔ K ∙ y = W} (C*(∏ i, L i)*T^3) := by
  classical
  obtain ⟨A,hA,shifts⟩ := shortFrame_translates K 3
  obtain ⟨c,hc,cut⟩ := intersectionBox_bound K 8
  refine ⟨c*A^6,by positivity,?_⟩
  intro F geo rank z L T independent hT widths box U
  have rankU : finrank K U = 3 := (finrank_span_eq_card independent).trans (Fintype.card_fin _)
  obtain ⟨w,hw,nw⟩ := exists_nonvertex_in_subspace (F := F) U (by omega)
  let Q := polar F w
  have hom := cubicPolar_homogeneous geo.1 w
  have proper : ¬geometric F ∣ geometric Q := by
    have nz : geometric Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap K (Alg K)).injective)).mpr nw
    intro dvd
    have bad := totalDegree_le_of_dvd_of_isDomain dvd nz
    have hF : (geometric F).IsHomogeneous 3 := geo.1.map _
    have hQ : (geometric Q).IsHomogeneous 2 := hom.map _
    rw [hF.totalDegree geo.2.ne_zero,hQ.totalDegree nz] at bad
    omega
  have cap := cut (A*T) (one_le_mul_of_one_le_of_one_le hA hT) F Q geo.2 geo.1.totalDegree_le
    (hom.totalDegree_le.trans (by decide)) proper
  norm_num at cap
  let Z := cap.1.toFinset
  let space (x : Vec K 8) := U ⊔ K ∙ x
  let S := {W : Submodule K (Vec K 8) | (∀ x ∈ W, eval x F = 0) ∧ ∃ y ∈ integralBox K 8 T, space y = W}
  have fibre (W : Submodule K (Vec K 8)) (hW : W ∈ S) :
      T^3/(∏ i, L i) ≤ ((Z.filter fun x ↦ space x = W).card:ℝ) := by
    obtain ⟨van,y,inside,eq⟩ := hW
    obtain ⟨s,size,properties⟩ := shifts 8 z L T independent hT widths box y inside
    apply size.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
    intro x hx
    obtain ⟨diff,short⟩ := properties x hx
    have ex : space x = W := (span_extension_translate U diff).trans eq
    have mx : x ∈ W := ex ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    have mw : w ∈ W := ex ▸ Submodule.mem_sup_left hw
    exact Finset.mem_filter.mpr ⟨cap.1.mem_toFinset.mpr ⟨⟨short,van _ mx⟩,polar_vanishes_on_subspace van mw _ mx⟩,ex⟩
  have prodPos : 0 < ∏ i, L i := Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (widths i).1
  have pos := div_pos (pow_pos (zero_lt_one.trans_le hT) 3) prodPos
  have sub : S ⊆ (Z.image space : Finset _) := by
    intro W mem
    have h := pos.trans_le (fibre W mem)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by exact_mod_cast h)
    exact Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  have finite := (Z.image space).finite_toSet.subset sub
  have mass : (S.ncard:ℝ)*(T^3/(∏ i, L i)) ≤ c*(A*T)^6 := calc
    _ = ∑ _ ∈ finite.toFinset, T^3/(∏ i, L i) := by simp [← Set.ncard_eq_toFinset_card]
    _ ≤ ∑ W ∈ finite.toFinset, ((Z.filter fun x ↦ space x = W).card:ℝ) :=
      Finset.sum_le_sum fun W hW ↦ fibre W (finite.mem_toFinset.mp hW)
    _ ≤ (Z.card:ℝ) := by exact_mod_cast
        ((Finset.sum_card_fiberwise_eq_card_filter Z finite.toFinset space).le.trans (Finset.card_filter_le ..))
    _ ≤ _ := by simpa only [Z,← Set.ncard_eq_toFinset_card] using cap.2
  refine ⟨finite,?_⟩
  calc
    (S.ncard:ℝ) ≤ c*(A*T)^6 / (T^3/(∏ i, L i)) := (le_div_iff₀ pos).mpr mass
    _ = _ := by field_simp [prodPos.ne', (zero_lt_one.trans_le hT).ne']

end DimensionGrowth
