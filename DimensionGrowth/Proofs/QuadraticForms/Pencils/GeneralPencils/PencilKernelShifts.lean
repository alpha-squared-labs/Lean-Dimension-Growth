/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths

/-! Recover the height of the original kernel by translating one lift of
each light value by the same finite set of integral kernel vectors. The
original box grows by a fixed field-dependent factor. -/

@[expose] public noncomputable section
open Module NumberField
namespace DimensionGrowth

/-- Every original K-subspace has enough integral shifts after a fixed
enlargement of the box. Both constants are uniform in the subspace
and its dimension. -/
theorem subspaceIntegral_shifts (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ q ≥ (1:ℝ), ∃ c ≥ (1:ℝ), ∀ U : Submodule K (Vec K n),
      ∀ R ≥ (1:ℝ), ∃ H : Finset (Vec K n), R^(finrank K U) ≤ c*planeHeight U*H.card ∧
        ∀ h ∈ H, h ∈ U ∧ h ∈ integralBox K n (q*R) := by
  classical
  obtain ⟨q,hq,scalars⟩ := integralScalars_lower K
  obtain ⟨c,hc,minima⟩ := latticeMinima K n
  let k := finrank ℚ K
  let bnd := max 1 (n:ℝ)
  let B := bnd^k*(2*q)
  have big : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left ..))
    (one_le_mul_of_one_le_of_one_le (by norm_num) hq)
  refine ⟨B,big,c,hc,?_⟩
  intro U R hR
  obtain ⟨b,short⟩ := relativeMinimumBasis U
  let I := Fin (finrank K U)
  let μ (i : I) := relMinimum U (i.val+1)
  have pos (i : I) : 0 < μ i := zero_lt_one.trans_le (relMinimum_one_le U (by omega) i.isLt)
  let W := 2*q*R
  have wp : 0 ≤ W := by dsimp [W]; positivity
  have choices (i : I) : ∃ T : Finset K, R/μ i ≤ T.card ∧
      ∀ t ∈ T, ∀ j : Fin n, integralWidth (t*(b i).val j) W := by
    by_cases fits : μ i ≤ R
    · obtain ⟨T,many,width⟩ := scalars (R/μ i) ((one_le_div (pos i)).mpr fits)
      refine ⟨T,many,?_⟩
      intro t ht j
      refine ⟨((width t ht).1.mul ((short i).1 j)),fun v ↦ ?_⟩
      rw [map_mul,mul_pow]
      calc
        _ ≤ (q*(R/μ i))*(2*μ i) := mul_le_mul ((width t ht).2 v) ((short i).2 j v)
          (pow_nonneg (apply_nonneg ..) _) (by have := pos i; positivity)
        _ = W := by dsimp [W]; field_simp [(pos i).ne']
    · refine ⟨{0},by simpa using (div_le_one (pos i)).mpr (le_of_not_ge fits),?_⟩
      rintro t ht j
      rw [Finset.mem_singleton.mp ht,zero_mul]
      exact ⟨isIntegral_zero,fun v ↦ by simpa [zero_pow finrank_pos.ne'] using wp⟩
  choose T many bounded using choices
  let lift := U.subtype.comp (Fintype.linearCombination K b)
  have inj := Subtype.val_injective.comp b.linearIndependent.fintypeLinearCombination_injective
  let H := (Fintype.piFinset T).image lift
  have card : (H.card:ℝ) = ∏ i, ((T i).card:ℝ) := by
    rw [show H = _ from rfl,Finset.card_image_of_injective _ (show Function.Injective lift from inj),
      Fintype.card_piFinset,Nat.cast_prod]
  refine ⟨H,?_,?_⟩
  · have lower := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ ↦ div_nonneg (zero_le_one.trans hR) (pos i).le) (fun i _ ↦ many i)
    rw [Finset.prod_div_distrib,Fin.prod_const,← card] at lower
    have num := (div_le_iff₀ (Finset.prod_pos (s := Finset.univ) (fun i _ ↦ pos i))).mp lower
    calc
      _ ≤ (H.card:ℝ)*∏ i, μ i := num
      _ ≤ H.card*(c*planeHeight U) := mul_le_mul_of_nonneg_left (minima U).2.1 (Nat.cast_nonneg _)
      _ = _ := by ring
  · rintro h hh
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hh
    have size (j : Fin n) : integralWidth (lift t j) (B*R) := by
      let Z := W^((k:ℝ)⁻¹)
      have house := HouseBound.sum_const Finset.univ (fun (i : I) _ ↦
        houseBound_of_relativeWidth wp (bounded i (t i) (Fintype.mem_piFinset.mp ht i) j))
      have val : lift t j = ∑ i : I, t i*(b i).val j := by
        simp [lift,I,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply]
      rw [val]
      have power : Z^k = W := Real.rpow_inv_natCast_pow wp finrank_pos.ne'
      have rank : (finrank K U : ℝ) ≤ bnd := by
        apply le_trans _ (le_max_right _ _)
        exact_mod_cast (Submodule.finrank_le U).trans_eq (finrank_fin_fun K)
      have cap : (((Finset.univ : Finset I).card:ℝ)*Z)^k ≤ B*R := by
        rw [mul_pow,power,Finset.card_univ,Fintype.card_fin]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) rank _) wp).trans_eq
          (by dsimp only [B,W]; ring)
      exact ⟨house.relativeWidth.1,fun v ↦ (house.relativeWidth.2 v).trans cap⟩
    exact ⟨((Fintype.linearCombination K b) t).property,fun j ↦ (size j).1,fun j ↦ (size j).2⟩

theorem fiveDimensionalKernel_shifts (K : Type) [Field K] [NumberField K] :
    ∃ q ≥ (1:ℝ), ∃ c ≥ (1:ℝ), ∀ U : Submodule K (Vec K 9), finrank K U = 5 →
      ∀ R ≥ (1:ℝ), ∃ H : Finset (Vec K 9), R^5 ≤ c*planeHeight U*H.card ∧
        ∀ h ∈ H, h ∈ U ∧ h ∈ integralBox K 9 (q*R) := by
  obtain ⟨q,hq,c,hc,shift⟩ := subspaceIntegral_shifts K 9
  refine ⟨q,hq,c,hc,fun U rank R hR ↦ ?_⟩
  simpa only [rank] using shift U R hR

/-- Bound the number of original points over light values satisfying the
retained divisibility condition, including all their integral translates
in the common kernel. -/
def pencilOriginalBoxEstimate (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ A ≥ (1:ℝ), ∀ η > (0:ℝ), ∃ C > (0:ℝ), ∀ R ≥ (2:ℝ), ∀ (Z : Vec K 9 →ₗ[K] Vec K 4),
    Function.Surjective Z → Z '' integralBox K 9 1 ⊆ rectBox (fun _ ↦ R^A) →
    ∀ (Y : Set (Vec K 4)) (t : K), pencilPlaneDivisor (pencilSlopeSlice Y t) (R^A) →
    CardBound {x ∈ integralBox K 9 R | Z x ∈ pencilSlopeSlice Y t} (C*R^(7+η))

theorem fourCoordinateDivisorEstimate_of_originalBox {K : Type} [Field K] [NumberField K]
    (original : pencilOriginalBoxEstimate K) : fourCoordinateDivisorEstimate K := by
  classical
  obtain ⟨q,hq,c,hc,shifts⟩ := fiveDimensionalKernel_shifts K
  let m := (2:ℝ)^finrank ℚ K * q
  have mu : 1 ≤ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hq
  have mp := zero_lt_one.trans_le mu
  intro A hA η hη
  obtain ⟨D,hD,count⟩ := original A hA η hη
  refine ⟨D*m^(7+η)*c,by have cp := zero_lt_one.trans_le hc; positivity,?_⟩
  intro R hR Z onto rows Y t lifts data
  let S := pencilSlopeSlice Y t
  let U := LinearMap.ker Z
  let J := planeHeight U
  have ru : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le ru
  have jp : 0 < J := Height.mulHeight_pos _
  have grow := le_mul_of_one_le_left rp.le mu
  have power := Real.rpow_le_rpow rp.le grow (zero_le_one.trans hA)
  obtain ⟨Q,d,degree,hom,nz,coeff,div⟩ := data
  have bound := count (m*R) (hR.trans grow) Z onto
    (fun y hy i ↦ ⟨(rows hy i).1,fun v ↦ ((rows hy i).2 v).trans power⟩) Y t
    ⟨Q,d,degree,hom,nz,fun h hh ↦ (coeff h hh).mono power,div⟩
  have dim := Z.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  obtain ⟨H,many,fit⟩ := shifts U (by change finrank K (LinearMap.ker Z) = 5; omega) R ru
  choose rep box image using fun y : S ↦ lifts y.property.1
  let f (w : S × Vec K 9) := rep w.1 + w.2
  have recover (y : S) (h) (hh : h ∈ H) : Z (f (y,h)) = y.val := by
    change Z (rep y + h) = y.val
    rw [map_add,image,show Z h = 0 from (fit h hh).1,add_zero]
  have into : Set.MapsTo f (Set.univ ×ˢ (H : Set _)) {x ∈ integralBox K 9 (m*R) | Z x ∈ S} := by
    rintro ⟨y,h⟩ ⟨_,hh⟩
    have w (i) : integralWidth (rep y i+h i) (m*R) := by
      rw [show m*R = 2^finrank ℚ K*(q*R) from mul_assoc ..]
      exact integralWidth_add_same (by positivity)
        ⟨(box y).1 i,fun v ↦ ((box y).2 i v).trans (le_mul_of_one_le_left rp.le hq)⟩
        ⟨(fit h hh).2.1 i,(fit h hh).2.2 i⟩
    exact ⟨⟨fun i ↦ (w i).1,fun i ↦ (w i).2⟩,(recover y h hh) ▸ y.property⟩
  have inj : (Set.univ ×ˢ (H : Set _)).InjOn f := by
    rintro ⟨x,h⟩ ⟨_,hh⟩ ⟨y,k⟩ ⟨_,hk⟩ eq
    have same : x = y := Subtype.ext ((recover x h hh).symm.trans ((congrArg Z eq).trans (recover y k hk)))
    subst y
    exact Prod.ext rfl (add_left_cancel eq)
  have finiteBox : (integralBox K 9 R).Finite := (zeroBox_finite (0 : Poly K 9) R ru).subset
    (fun x hx ↦ ⟨hx,map_zero _⟩)
  have finite : S.Finite := (finiteBox.image Z).subset (fun y hy ↦ lifts hy.1)
  have upper := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard_of_injOn _ into inj bound.1)
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_coe_set_eq,Set.ncard_coe_finset,Nat.cast_mul] at upper
  refine ⟨finite,(le_of_mul_le_mul_right ?_ (pow_pos rp 5))⟩
  calc
    (S.ncard:ℝ)*R^5 ≤ S.ncard*(c*J*H.card) := mul_le_mul_of_nonneg_left many (Nat.cast_nonneg _)
    _ = (S.ncard*H.card)*(c*J) := by ring
    _ ≤ (D*(m*R)^(7+η))*(c*J) := mul_le_mul_of_nonneg_right (upper.trans bound.2) (by positivity)
    _ = ((D*m^(7+η)*c)*R^(2+η)*J)*R^5 := by
      rw [Real.mul_rpow mp.le rp.le,show (7:ℝ)+η = 2+η+5 by ring,Real.rpow_add rp,Real.rpow_ofNat]; ring

end DimensionGrowth
