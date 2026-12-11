/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.PrimePrimitiveCoordinates
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.BoundaryProjectionHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights

/-! The finite-place height gain for a rational point at infinity in
the strong coefficient-height cutoff. Containment of the image coordinate ideal in P times the original
coordinate ideal supplies the full prime norm over any number field. -/

public noncomputable section
open NumberField Matrix Module
open scoped Classical BigOperators
namespace DimensionGrowth

theorem integralMatrix_primeHeight {K : Type} [Field K] [NumberField K] {m n : ℕ}
    (P : Ideal (Integers K)) [P.IsMaximal] (A : Matrix (Fin m) (Fin n) (Integers K))
    (z : Vec (Integers K) n) (primitive : ∃ i, z i ∉ P)
    (ny : A *ᵥ z ≠ 0) (gain : ∀ i, (A *ᵥ z) i ∈ P)
    (U : InfinitePlace K → ℝ) (cap : ∀ v i j, v (A i j:K) ≤ U v) :
    (P.absNorm:ℝ)*Height.mulHeight (fun i ↦ ((A *ᵥ z) i:K)) ≤
      (n:ℝ)^(finrank ℚ K)*(∏ v, (U v)^v.mult)*Height.mulHeight (fun i ↦ (z i:K)) := by
  obtain ⟨k,hk⟩ := primitive
  obtain ⟨l,hl⟩ := Function.ne_iff.mp ny
  let : Nonempty (Fin m) := ⟨l⟩
  let y := A *ᵥ z
  let I := Ideal.span (Set.range z)
  let J := Ideal.span (Set.range y)
  have nz : z ≠ 0 := fun h ↦ hk (congrFun h k ▸ P.zero_mem)
  have posNorm {ι : Type} {w : ι → Integers K} (nw : w ≠ 0) : 0 < (Ideal.span (Set.range w)).absNorm := by
    apply Nat.pos_of_ne_zero
    rw [Ne,Ideal.absNorm_eq_zero_iff,Ideal.span_eq_bot]
    exact fun zero ↦ nw (funext fun i ↦ zero _ (Set.mem_range_self i))
  have coprime : IsCoprime P I := Ideal.isCoprime_iff_sup_eq.mpr
    ((inferInstance : P.IsMaximal).out.2 _ (left_lt_sup.mpr fun sub ↦ hk (sub (Ideal.subset_span (Set.mem_range_self k)))))
  have inIJ : J ≤ P*I := by
    rw [Ideal.mul_eq_inf_of_isCoprime coprime]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨gain i,?_⟩
    change ∑ j, A i j*z j ∈ I
    exact I.sum_mem fun j _ ↦ I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self j))
  have finiteGain := Nat.le_of_dvd (posNorm ny) (Ideal.absNorm_dvd_absNorm_of_le inIJ)
  rw [map_mul] at finiteGain
  let Z (v : InfinitePlace K) := ⨆ i, v (z i:K)
  have posU (v : InfinitePlace K) := (show 0 ≤ v (A l k:K) from apply_nonneg ..).trans (cap v l k)
  have arch (v : InfinitePlace K) : (⨆ i, v (y i:K)) ≤ (n:ℝ)*U v * Z v := by
    apply ciSup_le
    intro i
    change v (((∑ j, A i j * z j : Integers K):K)) ≤ _
    rw [RingOfIntegers.coe_eq_algebraMap,map_sum]
    refine (v.val.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin n, U v * Z v := Finset.sum_le_sum fun j _ ↦ by
        rw [map_mul,map_mul]
        exact mul_le_mul (cap v i j) (Finite.le_ciSup (fun i ↦ v (z i:K)) j) (apply_nonneg ..) (posU v)
      _ = _ := by simp [mul_assoc]
  have product : ∏ v : InfinitePlace K, (⨆ i, v (y i:K))^v.mult ≤
      (n:ℝ)^finrank ℚ K * (∏ v, (U v)^v.mult) * ∏ v, (Z v)^v.mult := calc
    _ ≤ ∏ v : InfinitePlace K, ((n:ℝ)*U v*Z v)^v.mult := Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun _ ↦ apply_nonneg ..) _)
      (fun v _ ↦ pow_le_pow_left₀ (Real.iSup_nonneg fun _ ↦ apply_nonneg ..) (arch v) _)
    _ = _ := by simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]
  apply (mul_le_mul_iff_of_pos_right (Nat.cast_pos.mpr (posNorm nz) : 0 < (I.absNorm:ℝ))).mp
  have lower : (P.absNorm:ℝ)*I.absNorm ≤ J.absNorm := by exact_mod_cast finiteGain
  calc
    _ = Height.mulHeight (fun i ↦ (y i:K))*((P.absNorm:ℝ)*I.absNorm) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (Height.mulHeight_pos _).le
    _ = _ := integralTupleHeight y ny
    _ ≤ _ := product
    _ = _ := by rw [← integralTupleHeight z nz]; ring

/-- The frame used for the archimedean bound is global. The tangent
coordinates and their third column are tested after a separate local
change of frame at P. No archimedean bound on that change is needed. -/
theorem rationalBoundary_sourceHeight {K : Type} [Field K] [NumberField K] {m : ℕ}
    (P : Ideal (Integers K)) [P.IsMaximal] (A : Matrix (Fin m) (Fin 3) (Integers K))
    (w : Vec K 3) (nw : w ≠ 0) (image : (A.map (algebraMap (Integers K) K)) *ᵥ w ≠ 0)
    (U : InfinitePlace K → ℝ) (cap : ∀ v i j, v (A i j:K) ≤ U v) :
    let R := Localization.AtPrime P
    let d := algebraMap (Integers K) R
    ∀ (V : Matrix (Fin 3) (Fin 3) R), (∀ i, (A.map d * V) i 2 ∈ IsLocalRing.maximalIdeal R) →
      (∀ (z : Vec (Integers K) 3) (a : K), a ≠ 0 → (∀ i, (z i:K) = a*w i) → (∃ i, z i ∉ P) →
        ∃ t : Vec R 3, d ∘ z = V *ᵥ t ∧ t 0^2 ∈ IsLocalRing.maximalIdeal R ∧ t 1^2 ∈ IsLocalRing.maximalIdeal R) →
      (P.absNorm:ℝ) ≤ 3^(finrank ℚ K)*(∏ v, (U v)^v.mult)*Height.mulHeight w := by
  intro R d V last depth
  obtain ⟨z,a,na,scale,primitive⟩ := primePrimitiveTuple w nw P (NeZero.ne P)
  obtain ⟨t,coords,h0,h1⟩ := depth z a na scale primitive
  let L := IsLocalRing.maximalIdeal R
  have first := Ideal.IsPrime.mem_of_pow_mem (inferInstance : L.IsPrime) 2 h0
  have second := Ideal.IsPrime.mem_of_pow_mem (inferInstance : L.IsPrime) 2 h1
  have gain (i) : (A *ᵥ z) i ∈ P := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff R P _).mp
    change d ((A *ᵥ z) i) ∈ L
    rw [d.map_mulVec,coords,mulVec_mulVec,mulVec,dotProduct,Fin.sum_univ_three]
    exact L.add_mem (L.add_mem (L.mul_mem_left _ first) (L.mul_mem_left _ second)) (L.mul_mem_right _ (last i))
  let φ := algebraMap (Integers K) K
  have vector : φ ∘ z = a • w := funext scale
  have ny : A *ᵥ z ≠ 0 := by
    intro zero
    apply image
    funext i
    have eq := φ.map_mulVec A z i
    rw [zero,Pi.zero_apply,map_zero,vector,mulVec_smul,Pi.smul_apply,smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left na
  have height := integralMatrix_primeHeight P A z primitive ny gain U cap
  have same : (fun i ↦ (z i:K)) = a • w := vector
  rw [same,Height.mulHeight_smul_eq_mulHeight _ na] at height
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (Height.one_le_mulHeight _)).trans height

end DimensionGrowth
