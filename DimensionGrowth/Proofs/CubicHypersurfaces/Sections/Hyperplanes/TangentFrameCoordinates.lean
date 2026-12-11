/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.TangentCongruenceFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! A bounded rational integer clears the Cramer coordinates of all
tangent vectors. The determinant of each replaced column lies in the
same prime as the original determinant. Cancelling that ideal is what
keeps the denominator bounded over fields of arbitrary class number. -/

public noncomputable section
open NumberField Module Matrix
open scoped BigOperators
namespace DimensionGrowth

/-- Remove a single archimedean factor from the norm, including one of
the two factors at a complex place. -/
theorem normCofactor_width {K : Type} [Field K] [NumberField K] (a : 𝓞 K) (na : a ≠ 0)
    {H : ℝ} (bound : integralWidth (a:K) H) (v : InfinitePlace K) :
    (((Ideal.span {a}).absNorm:ℝ)/v (a:K))^finrank ℚ K ≤ H^(finrank ℚ K-1) := by
  classical
  let d := finrank ℚ K
  let m (w : InfinitePlace K) := w.mult - if w = v then 1 else 0
  have mult (w : InfinitePlace K) : m w + (if w = v then 1 else 0) = w.mult := by
    by_cases e : w = v
    · subst w
      simpa only [m,↓reduceIte] using Nat.sub_add_cancel (InfinitePlace.mult_pos (w := v))
    · simp [m,e]
  have total : (∑ w, m w) + 1 = d := calc
    _ = ∑ w, (m w + if w = v then 1 else 0) := by rw [Finset.sum_add_distrib]; simp
    _ = d := by simp_rw [mult]; exact InfinitePlace.sum_mult_eq
  let Q := ∏ w : InfinitePlace K, w (a:K)^m w
  have norm : ((Ideal.span {a}).absNorm:ℝ) = Q*v (a:K) := by
    rw [absNorm_span_eq_abs_fieldNorm,← InfinitePlace.prod_eq_abs_norm]
    conv_lhs => arg 2; ext w; rw [← mult w,pow_add]
    rw [Finset.prod_mul_distrib]
    simp [Q,apply_ite]
  rw [norm,mul_div_cancel_right₀ _ (InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr na)).ne']
  calc
    Q^d = ∏ w : InfinitePlace K, (w (a:K)^d)^m w := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ ↦ pow_right_comm ..
    _ ≤ ∏ w : InfinitePlace K, H^m w := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun w _ ↦ pow_le_pow_left₀ (by positivity) (bound.2 w) _)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,show ∑ w, m w = d-1 by omega]

private theorem tangentDet_mem {R k : Type} [CommRing R] [Field k] {n : ℕ}
    (red : R →+* k) (l : Vec k n) (nl : l ≠ 0) (A : Matrix (Fin n) (Fin n) R)
    (tangent : l ᵥ* A.map red = 0) : A.det ∈ RingHom.ker red := by
  rw [RingHom.mem_ker,red.map_det]
  by_contra nonzero
  exact nl (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr nonzero)) (tangent.trans (zero_vecMul _).symm))

private theorem integralDet_colWidths {K : Type} [Field K] [NumberField K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (𝓞 K)) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)
    (bound : ∀ i j, integralWidth (A i j:K) (L j)) :
    integralWidth (A.det:K) ((n.factorial:ℝ)^finrank ℚ K * ∏ j, L j) := by
  let ι := algebraMap (𝓞 K) K
  have width := integralDet_rowWidths (A.map ι).transpose L hL (fun j i ↦ bound i j)
  rw [show (A.det:K) = (A.map ι).det from ι.map_det A]
  simpa only [Matrix.det_transpose,Fintype.card_fin] using width

/-- The integer q=N((det A)/p) is common to all points. The width of
coordinate j gains its own column width L_j. -/
theorem tangentFrame_integralCoordinates {K k : Type} [Field K] [NumberField K] [Field k]
    (red : 𝓞 K →+* k) {n : ℕ} (l : Vec k n) (nl : l ≠ 0) (A : Matrix (Fin n) (Fin n) (𝓞 K))
    (nz : A.det ≠ 0) (tangent : l ᵥ* A.map red = 0) (L : Fin n → ℝ)
    (pos : ∀ j, 0 < L j) (bound : ∀ i j, integralWidth (A i j:K) (L j))
    (D : ℝ) (budget : ∏ j, L j ≤ D*(RingHom.ker red).absNorm) :
    let M := (n.factorial:ℝ)^finrank ℚ K*D
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ M ∧ ∀ (y : Vec (𝓞 K) n), l ⬝ᵥ (red ∘ y) = 0 →
      ∀ S : ℝ, 0 ≤ S → (∀ i, integralWidth (y i:K) S) →
        ∃ z : Vec (𝓞 K) n, A *ᵥ z = (q:𝓞 K) • y ∧
          ∀ j, integralWidth (z j:K) (M^finrank ℚ K*S/L j) := by
  classical
  intro M
  let I := RingHom.ker red
  let P := (I.absNorm:ℝ)
  let d := finrank ℚ K
  have hd : 0 < d := finrank_pos
  let F := (n.factorial:ℝ)^d
  have hF : 0 < F := pow_pos (by exact_mod_cast Nat.factorial_pos n) _
  let H := F*∏ j, L j
  have hH : 0 < H := mul_pos hF (Finset.prod_pos fun j _ ↦ pos j)
  have mem := tangentDet_mem red l nl A tangent
  obtain ⟨J,fac⟩ := Ideal.dvd_iff_le.mpr ((I.span_singleton_le_iff_mem).mpr mem)
  let q := J.absNorm
  have norm : (Ideal.span {A.det}).absNorm = I.absNorm*q := by rw [fac,map_mul]
  have nonzero := mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp nz)
  rw [norm] at nonzero
  have pq := Nat.pos_of_ne_zero (right_ne_zero_of_mul nonzero)
  have pp : 0 < P := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (left_ne_zero_of_mul nonzero))
  have hw := integralDet_colWidths A L (fun i ↦ (pos i).le) bound
  have arch : H ≤ M*P := by
    change F*(∏ j, L j) ≤ F*D*P
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left budget hF.le
  have qbound : (q:ℝ) ≤ M := by
    apply (mul_le_mul_iff_left₀ pp).mp
    have val := norm_le_relativeWidth hH.le A.det hw
    rw [norm,Nat.cast_mul] at val
    exact (mul_comm ..).le.trans (val.trans arch)
  refine ⟨q,pq,qbound,?_⟩
  intro y on S hS width
  have minors (j) : A.cramer y j ∈ I := by
    rw [cramer_apply]
    apply tangentDet_mem red l nl
    funext t
    by_cases e : t = j
    · subst t; simpa only [vecMul,map_apply,updateCol_self,Pi.zero_apply,Function.comp_def] using on
    · simpa only [vecMul,map_apply,updateCol_ne e,Pi.zero_apply] using congrFun tangent t
  have divides (j) : A.det ∣ (q:𝓞 K)*A.cramer y j := by
    apply Ideal.mem_span_singleton.mp
    rw [fac,mul_comm I J]
    exact Ideal.mul_mem_mul J.absNorm_mem (minors j)
  choose z hz using divides
  have scaled : A.det • z = (q:𝓞 K) • (A.cramer y) := funext fun j ↦ (hz j).symm
  have recover : A *ᵥ z = (q:𝓞 K) • y := by
    have e := congrArg A.mulVec scaled
    simp only [mulVec_smul,mulVec_cramer] at e
    exact funext fun i ↦ mul_left_cancel₀ nz (by simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm (q:𝓞 K)] using congrFun e i)
  refine ⟨z,recover,fun j ↦ ⟨(z j).property,fun v ↦ ?_⟩⟩
  let U := Function.update L j S
  let G := ∏ i ∈ Finset.univ.erase j, L i
  have gpos : 0 ≤ G := Finset.prod_nonneg fun i _ ↦ (pos i).le
  have product : G*L j = ∏ i, L i := Finset.prod_erase_mul _ _ (Finset.mem_univ j)
  have hn : F*G*L j = H := by rw [mul_assoc,product]
  have cr : integralWidth (A.cramer y j:K) (F*S*G) := by
    have w (i t) : integralWidth ((A.updateCol j y) i t:K) (U t) := by
      by_cases h : t = j
      · subst t; simpa only [U,Function.update_self,updateCol_self] using width i
      · simpa only [U,Function.update_of_ne h,updateCol_ne h] using bound i t
    have hU (i) : 0 ≤ U i := by by_cases e : i = j <;> simp [U,e,hS,(pos i).le]
    have est := integralDet_colWidths (A.updateCol j y) U hU w
    simpa only [cramer_apply,U,Finset.prod_update_of_mem (Finset.mem_univ j),
      Finset.sdiff_singleton_eq_erase,F,G,mul_assoc] using est
  let δ := (A.det:K)
  have nd : v δ ≠ 0 := (InfinitePlace.pos_iff.mpr (RingOfIntegers.coe_ne_zero_iff.mpr nz)).ne'
  have scale : v (z j:K) = ((q:ℝ)/v δ)*v (A.cramer y j:K) := by
    have eq := congrArg (fun t : 𝓞 K ↦ v (t:K)) (hz j)
    simp only [map_mul,map_natCast,v.map_natCast] at eq
    rw [div_mul_eq_mul_div,eq_div_iff nd,mul_comm (v (z j:K))]
    exact eq.symm
  have cof := normCofactor_width A.det nz hw v
  rw [norm,Nat.cast_mul] at cof
  change (P*q/v δ)^d ≤ H^(d-1) at cof
  have scaledWidth : P^d*v (z j:K)^d ≤ H^(d-1)*(F*S*G) := by
    rw [scale,← mul_pow,← mul_assoc,← mul_div_assoc,mul_pow]
    exact mul_le_mul cof (cr.2 v) (by positivity) (by positivity)
  apply (le_div_iff₀ (pos j)).mpr
  apply (mul_le_mul_iff_right₀ (pow_pos pp d)).mp
  calc
    P^d*(v (z j:K)^d*L j) = (P^d*v (z j:K)^d)*L j := (mul_assoc ..).symm
    _ ≤ (H^(d-1)*(F*S*G))*L j := mul_le_mul_of_nonneg_right scaledWidth (pos j).le
    _ = H^d*S := by rw [show H^d = H^(d-1)*H by rw [← pow_succ,show d-1+1=d by omega],← hn]; ring
    _ ≤ (M*P)^d*S := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH.le arch _) hS
    _ = _ := by rw [mul_pow]; ring

end DimensionGrowth
