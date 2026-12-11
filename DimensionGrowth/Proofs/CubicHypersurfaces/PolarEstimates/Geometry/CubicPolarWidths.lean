/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Relative widths for a cubic polar, with separate bounds for the
evaluation point, the differentiating vector and the coefficients. -/

public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

theorem houseBound_of_relativeWidth {x : K} {T : ℝ} (hT : 0 ≤ T) (hx : integralWidth x T) :
    HouseBound x (T^((finrank ℚ K : ℝ)⁻¹)) := by
  refine ⟨hx.1,fun v ↦ le_of_pow_le_pow_left₀ (n := finrank ℚ K) finrank_pos.ne'
    (Real.rpow_nonneg hT _) ?_⟩
  rw [Real.rpow_inv_natCast_pow hT finrank_pos.ne']
  exact hx.2 v

theorem HouseBound.relativeWidth {x : K} {R : ℝ} (bound : HouseBound x R) :
    integralWidth x (R^finrank ℚ K) :=
  ⟨bound.1,fun v ↦ pow_le_pow_left₀ (apply_nonneg ..) (bound.2 v) _⟩

theorem HouseBound.sum_const {ι : Type*} (S : Finset ι) {f : ι → K} {R : ℝ}
    (h : ∀ i ∈ S, HouseBound (f i) R) : HouseBound (∑ i ∈ S, f i) ((S.card:ℝ)*R) := by
  refine ⟨(integralClosure ℤ K).sum_mem fun i hi ↦ (h i hi).1,fun v ↦ (v.val.sum_le _ _).trans ?_⟩
  calc
    _ ≤ ∑ _ ∈ S, R := Finset.sum_le_sum fun i hi ↦ (h i hi).2 v
    _ = _ := by simp

/-- Evaluating a first polar costs two powers of the point width and one
power of the direction width. The constant precedes the cubic. -/
theorem cubicPolar_width (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D ≥ (1:ℝ), ∀ (P : Poly K n), P.IsHomogeneous 3 → ∀ {H U V : ℝ}, 0 ≤ H → 0 ≤ U → 0 ≤ V →
      largeCoefficients P H → ∀ (x y : Vec K n), x ∈ integralBox K n U → y ∈ integralBox K n V →
      integralWidth (eval x (polar P y)) (D*H*U^2*V) := by
  classical
  let d := finrank ℚ K
  let c := (n:ℝ)*((n+1).choose 2 : ℝ)*3
  refine ⟨max 1 (c^d),le_max_left ..,?_⟩
  intro P hom H U V hH hU hV size x y hx hy
  let root (T : ℝ) := T^((d:ℝ)⁻¹)
  have powRoot (T : ℝ) (h : 0 ≤ T) : (root T)^d = T := Real.rpow_inv_natCast_pow h finrank_pos.ne'
  have bound (j : Fin n) (m : Fin n →₀ ℕ) (hm : m ∈ (pderiv j P).support) :
      HouseBound ((pderiv j P).coeff m) (root H * 3) := by
    have nonzero := mem_support_iff.mp hm
    rw [coeff_pderiv] at nonzero ⊢
    have orig := mem_support_iff.mpr (left_ne_zero_of_mul nonzero)
    have hdeg : ((m + Finsupp.single j 1 : Fin n →₀ ℕ) j) ≤ 3 :=
      (le_degreeOf_of_mem_support j orig).trans ((degreeOf_le_totalDegree P j).trans hom.totalDegree_le)
    have mult : m j + 1 ≤ 3 := by simpa using hdeg
    have factor := (HouseBound.natCast (K := K) (m j + 1)).mono (by exact_mod_cast mult : ((m j + 1 : ℕ):ℝ) ≤ 3)
    simpa only [Nat.cast_add,Nat.cast_one] using (houseBound_of_relativeWidth hH (size _ orig)).mul factor
  have term (j) := homogeneousEval_house (show (pderiv j P).IsHomogeneous 2 from hom.pderiv)
    (mul_nonneg (Real.rpow_nonneg hH _) (by norm_num) : 0 ≤ root H * 3) (sq_nonneg (root U))
    (bound j) x (fun i ↦ houseBound_of_relativeWidth hU ⟨hx.1 i,hx.2 i⟩)
  have sum := HouseBound.sum_const Finset.univ (fun j _ ↦
    (houseBound_of_relativeWidth hV (show integralWidth (y j) V from ⟨hy.1 j,hy.2 j⟩)).mul (term j))
  have evaluated : HouseBound (eval x (polar P y)) (c*root H*(root U)^2*root V) := by
    simp only [polar,smul_eq_C_mul,map_sum,map_mul,eval_C,Finset.card_univ,Fintype.card_fin] at sum ⊢
    convert sum using 1
    dsimp only [c]
    rw [show n+2-1 = n+1 by omega]
    ring
  obtain ⟨integer,arch⟩ := evaluated.relativeWidth
  refine ⟨integer,fun v ↦ (arch v).trans ?_⟩
  change (c*root H*root U^2*root V)^d ≤ _
  rw [mul_pow,mul_pow,mul_pow,pow_right_comm (root U),powRoot H hH,powRoot U hU,powRoot V hV]
  gcongr
  exact le_max_right ..

end DimensionGrowth
