/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFiveSquarePolarBorder
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareSingularSpace

/-! The fifth-minor height estimate in a rank-one square frame of the
original cubic, with the original singular space, vertex and axis. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Module Height
namespace DimensionGrowth.RankFiveSquarePolar

variable {k : Type} [Field k] {n : ℕ}

/-- Three quotient coordinates in their original ambient basis. -/
def normalRows (L : Vec k n →ₗ[k] Vec k 5 × Vec k 3) : Matrix (Fin 3) (Fin n) k :=
  ((LinearMap.snd k (Vec k 5) (Vec k 3)).comp L).toMatrix'

def hessianWeights (k : Type) [Field k] : Vec k 5 := ![2,1,2,1,1]

/-- The two diagonal coefficients acquire factors of two under
polarization. The three mixed coefficients retain weight one. -/
def outputRows (L : Vec k n →ₗ[k] Vec k 5 × Vec k 3) : Matrix (Fin 5) (Fin n) k :=
  (LinearMap.pi (fun i ↦ hessianWeights k i • ((LinearMap.proj i).comp
    ((LinearMap.fst k (Vec k 5) (Vec k 3)).comp L)))).toMatrix'

theorem normalRows_apply (L : Vec k n →ₗ[k] Vec k 5 × Vec k 3) (x : Vec k n) :
    normalRows L *ᵥ x = (L x).2 := LinearMap.toMatrix'_mulVec _ x

theorem outputRows_apply (L : Vec k n →ₗ[k] Vec k 5 × Vec k 3) (x : Vec k n) (i : Fin 5) :
    (outputRows L *ᵥ x) i = hessianWeights k i * (L x).1 i := by
  rw [outputRows,LinearMap.toMatrix'_mulVec]
  rfl

private theorem weights_ne_zero [CharZero k] (i : Fin 5) : hessianWeights k i ≠ 0 := by
  fin_cases i <;> norm_num [hessianWeights]

/-- The five Hessian rows depend only on the value of the polar at this direction. -/
theorem rows_of_polarValues [CharZero k] (L : Vec k n →ₗ[k] Vec k 5 × Vec k 3)
    {F : Poly k n} (hom : F.IsHomogeneous 3) (v : Vec k n)
    (values : ∀ x,eval x (polar F v)=dot (L v).1 (ternarySquareCentreMap (L x).2)) (i j : Fin n) :
    hessian F v i j = quadrics (normalRows L 0) (normalRows L 1) (normalRows L 2) i j ⬝ᵥ
      (outputRows L *ᵥ v) := by
  let q (x : Vec k n) := dot (L v).1 (ternarySquareCentreMap (L x).2)
  have diag (x : Vec k n) : x ⬝ᵥ hessian F v *ᵥ x = 2*q x := by
    dsimp only [q]
    rw [←values x,←cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom v)).2.2 x
  have pol (x y : Vec k n) : x ⬝ᵥ hessian F v *ᵥ y = q (x+y)-q x-q y := by
    have sum := diag (x+y)
    simp only [mulVec_add,add_dotProduct,dotProduct_add] at sum
    rw [show y ⬝ᵥ hessian F v *ᵥ x = x ⬝ᵥ hessian F v *ᵥ y from (hessian_isSymm ..).dotProduct_mulVec_comm] at sum
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    linear_combination sum - diag x - diag y
  let e (r : Fin n) : Vec k n := Pi.single r (1:k)
  have h := pol (e i) (e j)
  change Pi.single i (1:k) ⬝ᵥ hessian F v *ᵥ Pi.single j 1 = _ at h
  simp only [mulVec_single_one,single_dotProduct,one_mul,Matrix.col_apply] at h
  rw [h]
  have entry (a r) : (L (e r)).2 a = normalRows L a r := by
    have eq := congrFun (normalRows_apply L (e r)) a
    simpa [e] using eq.symm
  simp [q,map_add,ternarySquareCentreMap,quadrics,dot,dotProduct,Fin.sum_univ_succ,
    entry,outputRows_apply,hessianWeights]
  ring

/-- Polarizing the ground-field cubic on the normal kernel gives the
five Hessian coefficient rows of the nested determinant. -/
theorem groundFrame_hessian [CharZero k] {L : Vec k n →ₗ[k] Vec k 5 × Vec k 3}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {κ : k}
    (form : ∀ x, eval x F = dot (L x).1 (ternarySquareCentreMap (L x).2) + κ*((L x).2 2)^3)
    (v : Vec k n) (hv : normalRows L *ᵥ v=0) (i j : Fin n) :
    hessian F v i j = quadrics (normalRows L 0) (normalRows L 1) (normalRows L 2) i j ⬝ᵥ
      (outputRows L *ᵥ v) := by
  apply rows_of_polarValues L hom v
  exact fun x ↦ fiveTernary_squareFrame_polar form ((normalRows_apply L v) ▸ hv) x

/-- The eight tested rows cut out exactly the kernel of the original
surjective frame, hence the original vertex when its effective rank is eight. -/
theorem groundFrame_kernels [CharZero k] (L : Vec k n →ₗ[k] Vec k 5 × Vec k 3)
    (onto : Function.Surjective L) :
    Function.Surjective (normalRows L).mulVec ∧ Function.Surjective (firstTwo (normalRows L)).mulVec ∧
    Function.Surjective (fromRows (normalRows L) (outputRows L)).mulVec ∧
    (fromRows (normalRows L) (outputRows L)).mulVecLin.ker = L.ker := by
  have row (x : Vec k n) (i : Fin 2) :
      (firstTwo (normalRows L) *ᵥ x) i = (L x).2 i.castSucc :=
    congrFun (normalRows_apply L x) i.castSucc
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    obtain ⟨x,hx⟩ := onto (0,t)
    exact ⟨x,(normalRows_apply L x).trans (congrArg Prod.snd hx)⟩
  · intro t
    obtain ⟨x,hx⟩ := onto (0,![t 0,t 1,0])
    refine ⟨x,funext fun i ↦ ?_⟩
    rw [row,hx]
    fin_cases i <;> rfl
  · intro t
    obtain ⟨x,hx⟩ := onto (fun i ↦ t (.inr i)/hessianWeights k i, t ∘ Sum.inl)
    refine ⟨x,funext fun i ↦ ?_⟩
    rw [fromRows_mulVec]
    cases i with
    | inl i => exact congrFun ((normalRows_apply L x).trans (congrArg Prod.snd hx)) i
    | inr i =>
      change (outputRows L *ᵥ x) i = _
      rw [outputRows_apply,hx]
      exact mul_div_cancel₀ _ (weights_ne_zero i)
  · ext x
    change (fromRows (normalRows L) (outputRows L)) *ᵥ x=0 ↔ L x=0
    rw [fromRows_mulVec,normalRows_apply]
    constructor
    · intro h
      apply Prod.ext
      · funext i
        have eq := congrFun h (.inr i)
        change (outputRows L *ᵥ x) i = 0 at eq
        rw [outputRows_apply] at eq
        exact (mul_eq_zero.mp eq).resolve_left (weights_ne_zero i)
      · exact funext fun i ↦ congrFun h (.inl i)
    · intro h
      apply funext
      intro i
      cases i with
      | inl i => exact congrFun (congrArg Prod.snd h) i
      | inr i => change (outputRows L *ᵥ x) i=0; simp [outputRows_apply,h]

/-- Formula (10) expressed purely in the three relative Plücker heights.
The constant is uniform in the coefficients, frame and number field. -/
theorem groundFrame_height (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (k : Type) [Field k] [NumberField k] (F : Poly k n)
      (L : Vec k n →ₗ[k] Vec k 5 × Vec k 3) (κ : k), F.IsHomogeneous 3 → Function.Surjective L →
      (∀ x, eval x F = dot (L x).1 (ternarySquareCentreMap (L x).2) + κ*((L x).2 2)^3) →
      planeHeight (normalRows L).mulVecLin.ker * planeHeight L.ker *
        planeHeight (firstTwo (normalRows L)).mulVecLin.ker^2 ≤ C^finrank ℚ k*coeffHeight F^5 := by
  obtain ⟨b,hb,upper⟩ := rationalHessianSamples_height (fun t : Fin n × Fin n × Fin n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  refine ⟨(9*40320)*b^5,one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hb),?_⟩
  intro k _ _ F L κ hom onto form
  let W := normalRows L
  let U := outputRows L
  obtain ⟨sw,sb,sp,kp⟩ := groundFrame_kernels L onto
  have ind {ι : Type} [Fintype ι] (A : Matrix ι (Fin n) k) (sur : Function.Surjective A.mulVec) :
      LinearIndependent k A.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,A.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  have minor {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι (Fin n) k)
      (sur : Function.Surjective A.mulVec) : rowMinor A ≠ 0 := by
    obtain ⟨i,hi⟩ := some_minor_ne_zero A (ind A sur)
    exact fun zero ↦ hi (congrFun zero i)
  have est := hessianRows_height hom W U sw (minor W sw) (minor _ sp) (minor _ sb) (groundFrame_hessian hom form)
  have tensor := upper k F hom.totalDegree_le
  simp only [map_coordinateAxis] at tensor
  rw [←kp,sumRows_kernelHeight _ sp,commonKernel_planeHeight _ (ind _ sw),commonKernel_planeHeight _ (ind _ sb)]
  calc
    _ = _ := (mul_comm _ _).trans (by rw [←mul_assoc])
    _ ≤ _ := est
    _ ≤ (9*40320:ℝ)^finrank ℚ k*(b^finrank ℚ k * coeffHeight F)^5 := by gcongr
    _ = _ := by
      rw [mul_pow (b^finrank ℚ k),mul_pow ((9*40320):ℝ),pow_right_comm b]
      ring

end DimensionGrowth.RankFiveSquarePolar
