/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootGeometricHeight
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.GeometricNormalFlagModels
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalHeightAlternatives

/-! The large-radical branch for two singular spans on the same
hyperplane. All four flag heights are normalized over the fixed field. -/

public noncomputable section
open Module
namespace DimensionGrowth

theorem sharedRootPair_heightBudget {c f a a' s s' w h e B : ℝ} {R R' : ℕ}
    (hc : 1 ≤ c) (hf : 0 < f) (ha : 0 < a) (ha' : 0 < a') (hs : 0 < s) (hs' : 0 < s')
    (hw : 0 < w) (hh : 1 ≤ h) (he : 0 < e) (hb : 1 ≤ B) (low : f ≤ B^(19/25:ℝ))
    (rank : R=3 ∨ R=4) (rank' : R'=3 ∨ R'=4) (large : B^2 ≤ a) (large' : B^2 ≤ a')
    (tr : a*h^((R:ℝ)/2) ≤ c*f^((R:ℝ)/2)*s) (tr' : a'*h^((R':ℝ)/2) ≤ c*f^((R':ℝ)/2)*s')
    (main : e*w^2 ≤ c*f^2*h^3) (split : s*s' ≤ c*f*h*w) : e ≤ c^7*B^(28/25:ℝ) := by
  have cp := zero_lt_one.trans_le hc
  have hp := zero_lt_one.trans_le hh
  have bp := zero_lt_one.trans_le hb
  have cap := Real.log_le_log hf low
  have floor := Real.log_le_log (pow_pos bp 2) large
  have floor' := Real.log_le_log (pow_pos bp 2) large'
  rw [Real.log_rpow bp] at cap
  rw [Real.log_pow] at floor floor'
  have transverse {r : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
      (bound : x*h^((r:ℝ)/2) ≤ c*f^((r:ℝ)/2)*y) :
      Real.log x+(r:ℝ)/2*Real.log h ≤ Real.log c+(r:ℝ)/2*Real.log f+Real.log y := by
    have logBound := Real.log_le_log (mul_pos hx (Real.rpow_pos_of_pos hp _)) bound
    rwa [Real.log_mul hx.ne' (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp,
      Real.log_mul (mul_pos cp (Real.rpow_pos_of_pos hf _)).ne' hy.ne',
      Real.log_mul cp.ne' (Real.rpow_pos_of_pos hf _).ne',Real.log_rpow hf] at logBound
  have first := transverse ha hs tr
  have second := transverse ha' hs' tr'
  have root := Real.log_le_log (mul_pos he (pow_pos hw 2)) main
  rw [Real.log_mul he.ne' (pow_pos hw _).ne',Real.log_pow,
    Real.log_mul (mul_pos cp (pow_pos hf _)).ne' (pow_pos hp _).ne',Real.log_mul cp.ne' (pow_pos hf _).ne',
    Real.log_pow,Real.log_pow] at root
  have pair := Real.log_le_log (mul_pos hs hs') split
  rw [Real.log_mul hs.ne' hs'.ne',Real.log_mul (mul_pos (mul_pos cp hf) hp).ne' hw.ne',
    Real.log_mul (mul_pos cp hf).ne' hp.ne',Real.log_mul cp.ne' hf.ne'] at pair
  apply (Real.log_le_log_iff he (mul_pos (pow_pos cp _) (Real.rpow_pos_of_pos bp _))).mp
  rw [Real.log_mul (pow_pos cp _).ne' (Real.rpow_pos_of_pos bp _).ne',Real.log_pow,Real.log_rpow bp]
  rcases rank with rfl | rfl <;> rcases rank' with rfl | rfl <;>
    norm_num at floor floor' first second root ⊢ <;> linarith [Real.log_nonneg hh,Real.log_nonneg hb]

/-- The two radicals and spans may be conjugate. The bound on their
two linear factors, with the uniform coefficient r, is evaluated on
the same intermediate plane T as the binary determinant. -/
theorem sharedRootPair_largeRadicals (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n)
    (r : ℝ) (hr : 1 ≤ r) :
    ∃ D ≥ (1:ℝ), ∀ (F : Poly K n) (B : ℝ) (A S A' S' T : Submodule (Alg K) (Vec (Alg K) n))
      (H : Submodule K (Vec K n)) (R R' : ℕ), geoForm 3 F → 1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) →
      normalFlag (geometric F) A S (baseSpace H) R → normalFlag (geometric F) A' S' (baseSpace H) R' →
      finrank (Alg K) S+3=n → (R=3 ∨ R=4) → (R'=3 ∨ R'=4) →
      sharedRootTensorFlag (geometric F) (sectionVertexSpace (geometric F) (baseSpace H)) S T (baseSpace H) →
      B^2 ≤ geometricPlaneHeight K A → B^2 ≤ geometricPlaneHeight K A' →
      geometricPlaneHeight K S*geometricPlaneHeight K S' ≤
        r*coeffHeight F*geometricPlaneHeight K (baseSpace H)*geometricPlaneHeight K T →
      finrank K (sectionVertexSpace F H)+5=n ∧ planeHeight (sectionVertexSpace F H) ≤ D*B^(28/25:ℝ) ∧
        planeHeight (sectionVertexSpace F H) ≤ D*B^((finrank K (sectionVertexSpace F H):ℝ)/3) := by
  obtain ⟨p,_,transverse⟩ := geometricTransverse_overClosure K n
  obtain ⟨q,_,binary⟩ := sharedRootBinary_overClosure K n
  let c := max r (max p q)
  have rc : r ≤ c := le_max_left ..
  have pc : p ≤ c := (le_max_left ..).trans (le_max_right ..)
  have qc : q ≤ c := (le_max_right ..).trans (le_max_right ..)
  have hc := hr.trans rc
  refine ⟨c^7,one_le_pow₀ hc,?_⟩
  intro F B A S A' S' T H R R' geo hb low normal other size rank rank' flag large large' split
  let V := sectionVertexSpace F H
  let E := sectionVertexSpace (geometric F) (baseSpace H)
  have ve : baseSpace V=E := sectionVertex_baseChange F geo.1 H
  have dim : finrank K V+5=n := by
    have d : finrank (Alg K) E+2=finrank (Alg K) S := sharedRootTensor_kernelRank flag
    rw [←ve,baseSpace_finrank] at d
    omega
  let J := geometricPlaneHeight (n:=n) K
  have pos (P : Submodule (Alg K) (Vec (Alg K) n)) : 0 < J P := zero_lt_one.trans_le (geometricPlaneHeight_one_le P)
  have hf : 0 < coeffHeight F := Height.mulHeight_pos _
  have tr {P U : Submodule (Alg K) (Vec (Alg K) n)} {k : ℕ} (normal : normalFlag (geometric F) P U (baseSpace H) k) :
      J P*(J (baseSpace H))^((k:ℝ)/2) ≤ c*(coeffHeight F)^((k:ℝ)/2)*J U :=
    (transverse F P U (baseSpace H) k geo.1 geo.irreducible.ne_zero normal).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pc (Real.rpow_nonneg hf.le _)) (pos U).le)
  have e := binary F E S T (baseSpace H) geo.1 flag
  have bound := sharedRootPair_heightBudget hc hf (pos A) (pos A') (pos S) (pos S') (pos T)
    (geometricPlaneHeight_one_le (baseSpace H)) (pos E) hb low rank rank' large large' (tr normal) (tr other)
    (e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right qc (sq_nonneg _)) (pow_nonneg (pos _).le 3)))
    (split.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right rc hf.le) (pos _).le) (pos T).le))
  change geometricPlaneHeight K E ≤ c^7*B^(28/25:ℝ) at bound
  rw [←ve,geometricPlaneHeight_baseSpace] at bound
  have five : (5:ℝ) ≤ finrank K V := by exact_mod_cast (show 5 ≤ finrank K V by omega)
  refine ⟨dim,bound,bound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb ?_)
    (pow_nonneg (zero_le_one.trans hc) 7))⟩
  change 28/25 ≤ (finrank K V:ℝ)/3
  linarith

end DimensionGrowth
