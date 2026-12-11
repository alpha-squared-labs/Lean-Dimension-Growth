/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockNonopposite
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftPrimeAveraging
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Averaging the completed nonopposite scalar kernel over the actual
small-prime shifts at the two scales used in the count using smooth cubic slices. -/

public noncomputable section
open NumberField MvPolynomial
open scoped SchwartzMap Classical
namespace DimensionGrowth

/-- The precise condition for the nonopposite contribution to save
four powers in the squared count. At m=8 the fifth scale is sharp.
For a smooth sevenfold the saving is 77/18. -/
theorem smoothBlockNonopposite_scales (m : ℕ) (large : 8≤m) :
    4≤(1-(1:ℝ)/5)*(1+(m:ℝ)/2) ∧
    (1-(2:ℝ)/9)*(1+(9:ℝ)/2)=77/18 ∧ (4:ℝ)≤(1-2/9)*(1+9/2) := by
  have : (8:ℝ)≤m := by exact_mod_cast large
  exact ⟨by linarith,by norm_num,by norm_num⟩

/-- In either dyadic prime window the true, normalized nonopposite
contribution is O(B^(n-3-θ)). The complementary coordinate cost and
shift width are allowed the same fixed dilation A as the cutoff. -/
theorem smoothBlockNonopposite_average (weil : Claim.smoothLeadingFormSum) (K : Type) [Field K] [NumberField K]
    (m s : ℕ) (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (hA : 1≤A) :
    ∃ C ≥ (0:ℝ), ∀ (B t θ : ℝ) (ht : 0<t), 1≤B → t^(Module.finrank ℚ K)=B → 0≤θ →
      4≤(1-θ)*(1+(m:ℝ)/2) →
      (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      let L := B^θ
      ∀ (P Q : Ideal (𝓞 K)), P∈primeDyad K (B^(1-θ)) → ∀ (big : Q∈primeDyad K (B^(1+θ))),
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 → Nat.Coprime 3 (ringChar (𝓞 K ⧸ Q)) →
      ∀ (F : Poly (𝓞 K ⧸ Q) (m+s)), F.IsHomogeneous 3 →
      let F₀ := freezeTrailing (0:Vec (𝓞 K ⧸ Q) s) F
      F₀≠0 → singularCone (geometric F₀)⊆{0} → ∀ D : Finset (Vec (𝓞 K) (m+s)),
      (D:Set _)⊆shiftPool (K:=K) (m+s) P (A*B) →
      let red := fun x : Vec (𝓞 K) (m+s) ↦ (Ideal.Quotient.mk Q) ∘ x
      (∑ h∈D,‖∑' x,shiftProduct b w t ht h x*nonoppositePhysicalKernel ψ F (red h) (red x)‖)/L^(m+s)
          ≤ C*B^(((m+s:ℕ):ℝ)-3-θ) := by
  classical
  obtain ⟨c,cp,physical⟩ := smoothBlockNonopposite weil K m s b u w hw A hA
  let n := m+s
  let d := Module.finrank ℚ K
  let H := ((3:ℝ)^d*A)^n
  let e := (m:ℝ)/2
  have hp : 0≤H := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hA)) _
  have ep : 0≤e := by dsimp [e];positivity
  refine ⟨H*c*(2:ℝ)^e,by positivity,?_⟩
  intro B t θ ht one scale theta budget outer L P Q small big
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nontriv hc F hom F₀ nz sm D inside red
  let q : ℝ := Q.absNorm
  have bp := zero_lt_one.trans_le one
  have lp : 0<L := Real.rpow_pos_of_pos bp _
  have lo : 1≤L := Real.one_le_rpow one theta
  have qol : B≤q := calc
    B=B^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ B^(1+θ) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
    _ ≤ q := big.2.2.1
  have yp : 0≤q^e := Real.rpow_nonneg (bp.le.trans qol) _
  have pp : 0<(P.absNorm:ℝ) := (Real.rpow_pos_of_pos bp _).trans_le small.2.2.1
  have width : A*B/P.absNorm≤A*L := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
    apply (div_le_iff₀ pp).mpr
    calc
      B=L*B^(1-θ) := by dsimp only [L];rw [←Real.rpow_add bp,show θ+(1-θ)=1 by ring,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left small.2.2.1 lp.le
  have card₀ := (shiftPool_count n small.1 (mul_nonneg (zero_le_one.trans hA) bp.le)
    (one_le_mul_of_one_le_of_one_le hA lo) width).subset inside
  have card : (D.card:ℝ)≤H*L^n :=
    (by simpa only [Set.ncard_coe_finset] using card₀.2 : (D.card:ℝ)≤((3:ℝ)^d)^n*(A*L)^n).trans_eq
      (by dsimp only [H]; rw [mul_pow,mul_pow];ring)
  let Y (h : Vec (𝓞 K) n) := ‖∑' x,shiftProduct b w t ht h x*nonoppositePhysicalKernel ψ F (red h) (red x)‖
  have each (h : Vec (𝓞 K) n) : Y h≤c*B^s*q^e :=
    (physical Q big.1 B t ht one qol scale outer ψ nontriv hc F hom nz sm h).2
  have avg : (∑ h∈D,Y h)/L^n≤H*c*(B^s*q^e) := by
    apply (div_le_iff₀ (pow_pos lp _)).mpr
    calc
      _ ≤ ∑ _h∈D,c*B^s*q^e := Finset.sum_le_sum fun h _ ↦ each h
      _ = (D.card:ℝ)*(c*B^s*q^e) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (H*L^n)*(c*B^s*q^e) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = _ := by ring
  have upper : q^e≤(2:ℝ)^e*B^((1+θ)*e) :=
    (Real.rpow_le_rpow (bp.le.trans qol) big.2.2.2 ep).trans_eq (by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg bp.le _),←Real.rpow_mul bp.le])
  have exp : (s:ℝ)+(1+θ)*e≤(n:ℝ)-3-θ := by
    dsimp only [n,e]
    push_cast
    nlinarith
  apply avg.trans
  calc
    _ ≤ H*c*(B^s*((2:ℝ)^e*B^((1+θ)*e))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper (pow_nonneg bp.le _)) (mul_nonneg hp cp)
    _ = H*c*(2:ℝ)^e*B^((s:ℝ)+(1+θ)*e) := by rw [Real.rpow_add bp,Real.rpow_natCast];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one exp) (by positivity)

end DimensionGrowth
