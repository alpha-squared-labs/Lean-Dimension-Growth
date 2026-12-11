/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMixedPolar
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMonomialWeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights

/-! A single integral model for a seven-variable quotient cubic. The
scale is independent of the coefficient and pencil member. A mixed
partial recovers each coefficient with multiplicity dividing six. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

private theorem mixedPartial_six {k : Type} [Field k] {n : ℕ} (G : Poly k n) (i j l : Fin n) :
    ∃ b : ℕ, b ≤ 6 ∧ (b:k)*(pderiv l (pderiv j (pderiv i G))).coeff 0 =
      6*G.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1) := by
  classical
  have idx : (Finsupp.single l 1 + Finsupp.single j 1 + Finsupp.single i 1 : Fin n →₀ ℕ) =
      Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1 := by abel
  simp only [coeff_pderiv,zero_add,idx,Finsupp.zero_apply,Nat.cast_zero,zero_add,mul_one]
  refine ⟨if i=j ∧ j=l then 1 else if i=j ∨ i=l ∨ j=l then 3 else 6,by split_ifs <;> decide,?_⟩
  by_cases a : i = j <;> by_cases b : i = l <;> by_cases c : j = l <;>
    simp_all [eq_comm] <;> ring

theorem cubicQuotient_boundedCoefficients (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (A : Matrix (Fin 7) (Fin n) K) (G : Poly K 7) (T : ℝ),
      LinearIndependent K A.row → G.IsHomogeneous 3 → 1 ≤ T → (∀ i, A.row i ∈ integralBox K n T) →
      ∃ s : K, s ≠ 0 ∧ ∀ m, HouseBound ((s • G).coeff m) (C*coeffHeight (linearPullback A.mulVecLin G)*T^18) := by
  classical
  obtain ⟨D,hD,polarBound⟩ := cubicMixedPolar_width K n
  obtain ⟨a,ha,balance⟩ := cubicFrame_balanceCoefficients K
  let N := ((7*Nat.factorial 7:ℕ):ℝ)^finrank ℚ K
  have hu : 1 ≤ N := one_le_pow₀ (by norm_num [Nat.factorial])
  let C := 6*D*a*N^3
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hD) ha) (one_le_pow₀ hu)
  refine ⟨C,hc,?_⟩
  intro A G T ind hom unit rows
  let F := linearPullback A.mulVecLin G
  obtain ⟨r,size⟩ := balance n F
  let G' := (r:K) • G
  have homG : G'.IsHomogeneous 3 := by simpa only [G',smul_eq_C_mul] using hom.C_mul (r:K)
  have scaled : linearPullback A.mulVecLin G' = (r:K) • F := by simp [linearPullback,smul_eq_C_mul,G',F]
  obtain ⟨cols,nz⟩ := some_minor_ne_zero A ind
  let Δ := rowMinor A cols
  let U := N*T^6
  have uunit : 1 ≤ U := one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ unit)
  have lifts (i) : frameCofactorLift A cols i ∈ integralBox K n U := by
    simpa [U,N,cofactorWidth] using frameCofactorLift_relativeBox A (fun _ ↦ T) (fun _ ↦ unit) rows cols i
  let W := D*(a*coeffHeight F)*U*U*U
  have ew : 1 ≤ a*coeffHeight F := one_le_mul_of_one_le_of_one_le ha (Height.one_le_mulHeight _)
  have wu : 1 ≤ W := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD ew) uunit) uunit) uunit
  have values (i j l : Fin 7) : HouseBound (Δ^3*(pderiv l (pderiv j (pderiv i G'))).coeff 0) W := by
    have mixed := polarBound (linearPullback A.mulVecLin G') (homogeneous_linearPullback _ homG)
      (a*coeffHeight F) U U U (zero_le_one.trans ew) (zero_le_one.trans uunit) (zero_le_one.trans uunit)
      (zero_le_one.trans uunit) (scaled ▸ size) _ _ _ (lifts i) (lifts j) (lifts l)
    rw [cubicMixedPolar_frameMinor] at mixed
    exact HouseBound.of_width mixed wu
  let s : K := 6*Δ^3*(r:K)
  refine ⟨s,mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nz)) r.ne_zero,?_⟩
  intro m
  have target : 6*W = C*coeffHeight F*T^18 := by dsimp only [W,C,U]; ring
  change HouseBound _ (C*coeffHeight F*T^18)
  rw [← target]
  by_cases zero : (s • G).coeff m = 0
  · rw [zero]
    refine ⟨isIntegral_zero,fun v ↦ by rw [map_zero]; linarith⟩
  have inG : G.coeff m ≠ 0 := fun h ↦ zero (by simp [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,h])
  have dm : m.degree = 3 := by rw [Finsupp.degree_eq_weight_one]; exact hom inG
  obtain ⟨i,j,l,rfl⟩ := cubic_exponent_triple dm
  obtain ⟨b,hb,eq⟩ := mixedPartial_six G' i j l
  have integral := (HouseBound.natCast (K := K) b).mul (values i j l)
  have identity : (s • G).coeff (Finsupp.single i 1+Finsupp.single j 1+Finsupp.single l 1) =
      (b:K)*(Δ^3*(pderiv l (pderiv j (pderiv i G'))).coeff 0) := by
    rw [mul_left_comm,eq]
    simp only [s,G',AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul]
    ring
  rw [identity]
  exact integral.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (zero_le_one.trans wu))

end DimensionGrowth
