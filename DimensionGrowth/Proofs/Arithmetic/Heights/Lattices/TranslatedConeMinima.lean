/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeDirectionFrame
import Mathlib.Algebra.MvPolynomial.Funext

/-! The linear forms on a translated affine cone, including the constant
term and the scale of its integral box. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial NumberField
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Store the scaled linear coefficients, the original coefficients and
the constant term. The middle three slots recover the row over the base field. -/
def translatedConeRow (l : k) (v : Vec k 3) : Vec k 3 →ₗ[k] Vec k 7 where
  toFun a := ![l*a 0,l*a 1,l*a 2,a 0,a 1,a 2,-dot a v]
  map_add' a b := by
    ext i
    fin_cases i <;> simp [dot,mul_add,add_mul,Finset.sum_add_distrib,neg_add_rev,add_comm]
  map_smul' s a := by
    ext i
    fin_cases i <;> simp [dot,smul_eq_mul,Finset.mul_sum,mul_assoc,mul_left_comm]

theorem translatedConeRow_injective (l : k) (v : Vec k 3) : Function.Injective (translatedConeRow l v) := by
  intro a b eq
  funext i
  fin_cases i
  · exact congrFun eq 3
  · exact congrFun eq 4
  · exact congrFun eq 5

/-- The linear substitution dual to the embedded rows. -/
def translatedConeInput (l : k) (v : Vec k 3) : Vec k 7 →ₗ[k] Vec k 3 where
  toFun w := ![l*w 0 + w 3 - w 6*v 0, l*w 1 + w 4 - w 6*v 1, l*w 2 + w 5 - w 6*v 2]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add,add_mul] <;> ring
  map_smul' s x := by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

theorem translatedConeRow_pair (l : k) (v a : Vec k 3) (w : Vec k 7) :
    dot (translatedConeRow l v a) w = dot a (translatedConeInput l v w) := by
  simp [translatedConeRow,translatedConeInput,dot,Fin.sum_univ_succ]
  ring

/-- A short row counts the cost of the full affine form on the original
box, including the possibly nonintegral vertex. -/
theorem translatedConeRow_width {K : Type} [Field K] [NumberField K] (l : ℕ) (v a : Vec K 3)
    {B W : ℝ} (hB : 1 ≤ B) (hW : 1 ≤ W) (scale : B^((finrank ℚ K:ℝ)⁻¹) ≤ l)
    (short : translatedConeRow (l:K) v a ∈ integralBox K 7 W) (x : Vec K 3) (box : x ∈ integralBox K 3 B) :
    integralWidth (dot a (x-v)) ((4:ℝ)^finrank ℚ K * W) := by
  let r := finrank ℚ K
  let R := W^((r:ℝ)⁻¹)
  have hw (j) := houseBound_of_relativeWidth (zero_le_one.trans hW)
    (show integralWidth (translatedConeRow (l:K) v a j) W from ⟨short.1 j,short.2 j⟩)
  have integ (i : Fin 3) : IsIntegral ℤ (a i) := by
    fin_cases i
    · exact short.1 3
    · exact short.1 4
    · exact short.1 5
  have scaled (i : Fin 3) : HouseBound ((l:K)*a i) R := by
    fin_cases i
    · exact hw 0
    · exact hw 1
    · exact hw 2
  have constant : HouseBound (-dot a v) R := hw 6
  have term (i : Fin 3) : HouseBound (a i*x i) R := by
    refine ⟨(integ i).mul (box.1 i),fun σ ↦ ?_⟩
    have h := (houseBound_of_relativeWidth (zero_le_one.trans hB)
      (show integralWidth (x i) B from ⟨box.1 i,box.2 i⟩)).2 σ
    rw [map_mul]
    calc
      _ ≤ σ (a i) * (l:ℝ) := mul_le_mul_of_nonneg_left (h.trans scale) (apply_nonneg ..)
      _ = σ ((l:K)*a i) := by rw [map_mul,σ.map_natCast,mul_comm]
      _ ≤ _ := (scaled i).2 σ
  have sum := (HouseBound.sum_const Finset.univ (fun i _ ↦ term i)).add constant
  have eq : dot a (x-v) = (∑ i, a i*x i) + -dot a v := by
    rw [← sub_eq_add_neg]
    simp only [dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [eq]
  have size : (((Finset.univ : Finset (Fin 3)).card:ℝ)*R+R)^r = (4:ℝ)^r*W := by
    rw [Finset.card_univ,Fintype.card_fin,show ((3:ℕ):ℝ)*R+R = 4*R by push_cast; ring,
      mul_pow,Real.rpow_inv_natCast_pow (zero_le_one.trans hW) (show r ≠ 0 from finrank_pos.ne')]
  exact size ▸ sum.relativeWidth

/-- One number-field frame for every original integral point. Its
relative width product is controlled by the coefficient height of the
seven-variable pullback, uniformly in the scale, the vertex and the cubic. -/
theorem translatedCone_minimumFrame (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ (l : ℕ) (v : Vec K 3) (B : ℝ), 1 ≤ B → B^((finrank ℚ K:ℝ)⁻¹) ≤ l →
      ∃ (T : Vec K 3 ≃ₗ[K] Vec K 3) (W : Fin 3 → ℝ), (∀ i, 1 ≤ W i) ∧
        (∀ x ∈ integralBox K 3 B, ∀ i, integralWidth (T (x-v) i) (W i)) ∧
        ∀ (G : Poly K 3), G.IsHomogeneous 3 → singularCone (geometric G) ⊆ {0} →
          ∏ i, W i ≤ C * coeffHeight (linearPullback (translatedConeInput (l:K) v) G) := by
  classical
  obtain ⟨D,hD,choose⟩ := smoothCubic_minimumFrame K 7
  let c := (4:ℝ)^finrank ℚ K
  have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
  refine ⟨c^3*D,one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) hD,?_⟩
  intro l v B hB scale
  let F := translatedConeRow (l:K) v
  let U := LinearMap.range F
  let e := LinearEquiv.ofInjective F (translatedConeRow_injective (l:K) v)
  have rank : finrank K U = 3 := e.finrank_eq.symm.trans (by simp)
  obtain ⟨b,L,_,unit,box,product⟩ := choose U rank
  let a := b.map e.symm
  let A := Matrix.of fun i ↦ a i
  have invert : IsUnit A := Matrix.linearIndependent_row_iff_isUnit.mp a.linearIndependent
  let T := LinearEquiv.ofBijective A.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr invert,Matrix.mulVec_surjective_iff_isUnit.mpr invert⟩
  have lift (i : Fin 3) : F (a i) = (b i : Vec K 7) := congrArg Subtype.val (e.apply_symm_apply (b i))
  refine ⟨T,fun i ↦ c*L i,fun i ↦ one_le_mul_of_one_le_of_one_le hc (unit i),?_,?_⟩
  · intro x hx i
    exact translatedConeRow_width l v (a i) hB (unit i) scale (lift i ▸ box i) x hx
  intro G hom smooth
  let H := linearPullback T.symm.toLinearMap G
  obtain ⟨hh,_,regular⟩ := smoothCubic_frame hom smooth T.symm (s := 1) one_ne_zero
  simp only [one_smul] at hh regular
  let M := Matrix.of fun i ↦ (b i : Vec K 7)
  have model : linearPullback M.mulVecLin H = linearPullback (translatedConeInput (l:K) v) G := by
    apply MvPolynomial.funext
    intro w
    have eq : M.mulVecLin w = T (translatedConeInput (l:K) v w) := by
      funext i
      change dot (b i : Vec K 7) w = dot (a i) _
      rw [← lift]
      exact translatedConeRow_pair ..
    simp only [H,eval_linearPullback,LinearEquiv.coe_toLinearMap,eq,LinearEquiv.symm_apply_apply]
  have bound := product H hh (singularCone_baseField regular)
  change ∏ i, L i ≤ D * coeffHeight (linearPullback M.mulVecLin H) at bound
  rw [model] at bound
  rw [Finset.prod_mul_distrib,Fin.prod_const,mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (pow_nonneg (zero_le_one.trans hc) _)

end DimensionGrowth
