/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityLifts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints

/-! A descended section of polynomial height gives its entire vertex
polynomial height, uniformly over the original number field. -/

public noncomputable section
open Module NumberField MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

theorem sectionVertexSpace_scale {K : Type} [Field K] {n : ℕ} (a : Kˣ) (F : Poly K n)
    (H : Submodule K (Vec K n)) : sectionVertexSpace ((a:K) • F) H = sectionVertexSpace F H := by
  have scale (v : Vec K n) : polar ((a:K) • F) v = C (a:K)*polar F v := by
    simp only [polar,smul_eq_C_mul,pderiv_C_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  ext v
  change (_ ∧ ∀ x ∈ H, eval x (polar ((a:K) • F) v) = 0) ↔ (_ ∧ ∀ x ∈ H, eval x (polar F v) = 0)
  simp only [scale,map_mul,eval_C,mul_eq_zero,Units.ne_zero,false_or]

private theorem sectionSample_box {K : Type} [Field K] [NumberField K] {n r : ℕ}
    {H : Submodule K (Vec K n)} (b : Basis (Fin r) K H) {T : ℝ} (hT : 0 ≤ T)
    (box : ∀ i, (b i : Vec K n) ∈ integralBox K n T) (u : Fin r → Fin 3) :
    frameEmbedding b (quadraticGridPoint u) ∈ integralBox K n
      ((((n+1:ℕ):ℝ)^finrank ℚ K*2^finrank ℚ K)*T) := by
  let d := finrank ℚ K
  have rank : r ≤ n := by
    have := (Submodule.finrank_le H).trans_eq (Module.finrank_fin_fun K)
    simpa [finrank_eq_card_basis b] using this
  have coeff : quadraticGridPoint (k := K) u ∈ integralBox K r (2^d) := by
    refine ⟨fun i ↦ isIntegral_natCast _,fun i v ↦ ?_⟩
    change v ((u i).val:K)^d ≤ (2:ℝ)^d
    rw [v.map_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show (u i).val ≤ 2 by omega)) _
  have each (j : Fin n) : integralWidth ((frameEmbedding b (quadraticGridPoint u)) j)
      ((((n+1:ℕ):ℝ)^d*2^d)*T) := by
    let column : Vec K r := fun i ↦ (b i : Vec K n) j
    have small : column ∈ integralBox K r T := ⟨fun i ↦ (box i).1 j,fun i ↦ (box i).2 j⟩
    have bound := integralDot_width (by positivity : (0:ℝ) ≤ 2^d) hT coeff small
    have eq : (frameEmbedding b (quadraticGridPoint u)) j = quadraticGridPoint u ⬝ᵥ column := by
      change (↑(b.equivFun.symm (quadraticGridPoint u)) : Vec K n) j = _
      simp [Basis.equivFun_symm_apply,Finset.sum_apply,column,dotProduct]
    rw [eq]
    refine ⟨bound.1,fun v ↦ (bound.2 v).trans ?_⟩
    gcongr
    exact_mod_cast (show r ≤ n+1 by omega)
  exact ⟨fun j ↦ (each j).1,fun j ↦ (each j).2⟩

private theorem gradientAt_box {K : Type} [Field K] [NumberField K] (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (F : Poly K n), F.IsHomogeneous 3 → ∀ {T X : ℝ}, 0 ≤ T → 0 ≤ X →
      largeCoefficients F T → ∀ x ∈ integralBox K n X, gradientAt F x ∈ integralBox K n (c*T*X^2) := by
  obtain ⟨c,one,bound⟩ := cubicPolar_width K n
  refine ⟨c,one,?_⟩
  intro F hom T X hT hX coeff x hx
  have each (j : Fin n) : integralWidth (gradientAt F x j) (c*T*X^2) := by
    have axis : Pi.single j (1:K) ∈ integralBox K n 1 := by
      refine ⟨fun i ↦ ?_,fun i v ↦ ?_⟩ <;> by_cases e : i=j <;>
        simp [e,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one,zero_pow finrank_pos.ne']
    have size := bound F hom hT hX zero_le_one coeff x _ hx axis
    simpa [eval_polar_eq_dot_gradient,dot,Pi.single_apply] using size
  exact ⟨fun j ↦ (each j).1,fun j ↦ (each j).2⟩

/-- A polynomial height bound, with the exponent fixed before either
the section or its cubic is chosen. No restriction on their ranks or
on the field of definition of an individual singular component is needed. -/
theorem sectionVertex_height (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    ∃ p ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∀ (F : Poly K n) (H : Submodule K (Vec K n)),
      F.IsHomogeneous 3 → coeffHeight F ≤ B^A → planeHeight H ≤ B^A →
      planeHeight (sectionVertexSpace F H) ≤ B^p := by
  classical
  obtain ⟨a,ha,balance⟩ := cubicFrame_balanceCoefficients K
  obtain ⟨c,hc,grad⟩ := gradientAt_box (K := K) n
  obtain ⟨t,ht,bases⟩ := flagSmallPlaneBasis K n A
  let d := finrank ℚ K
  let W := ((n+1:ℕ):ℝ)^d*2^d
  let V := (n.factorial:ℝ)^d*2^n
  obtain ⟨g,_,cap⟩ := constant_times_power_bound (c*a*W^2) (A+2*t)
  let P := max t g
  obtain ⟨p,hp,volume⟩ := constant_times_power_bound V (P*n)
  refine ⟨p,hp,?_⟩
  intro B two F H hom coeff height
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let N := coordinateAnnihilator H
  obtain ⟨b,small⟩ := bases B two H height
  obtain ⟨bN,smallN⟩ := bases B two N (by simpa [N,coordinateAnnihilator_height H] using height)
  obtain ⟨s,bal⟩ := balance n F
  let G := (s:K) • F
  have hg : G.IsHomogeneous 3 := by simpa [G,smul_eq_C_mul] using hom.C_mul (s:K)
  let L := frameEmbedding b
  have onto : LinearMap.range L = H := by
    ext x
    exact ⟨fun ⟨y,h⟩ ↦ h ▸ (b.equivFun.symm y).property,fun hx ↦
      ⟨b.equivFun ⟨x,hx⟩,congrArg Subtype.val (b.equivFun.symm_apply_apply _)⟩⟩
  let S := N ⊔ sectionGradientSamples G L
  let X := W*B^t
  have sampleBound (u : Fin (finrank K H) → Fin 3) :
      gradientAt G (L (quadraticGridPoint u)) ∈ integralBox K n (B^P) := by
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have tB := Real.rpow_nonneg bp.le t
    have smallPoint : L (quadraticGridPoint u) ∈ integralBox K n X := sectionSample_box b tB small u
    have size := grad G hg (mul_nonneg (zero_le_one.trans ha) (Height.mulHeight_pos _).le)
      (mul_nonneg hW tB) bal _ smallPoint
    have cost : c*(a*coeffHeight F)*X^2 ≤ B^P := calc
      _ ≤ c*(a*B^A)*X^2 := by gcongr
      _ = (c*a*W^2)*B^(A+2*t) := by
        dsimp only [X]
        rw [Real.rpow_add bp,mul_comm (2:ℝ) t,Real.rpow_mul bp.le,Real.rpow_two]
        ring
      _ ≤ _ := (cap B two).trans (Real.rpow_le_rpow_of_exponent_le bo (le_max_right ..))
    exact ⟨size.1,fun i v ↦ (size.2 i v).trans cost⟩
  have span : S ≤ integralBoxSpan S (B^P) := by
    apply sup_le
    · rw [← subspaceBasis_span bN]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨(le_sup_left : N ≤ S) (bN i).property,
        (smallN i).1,fun j v ↦ ((smallN i).2 j v).trans (Real.rpow_le_rpow_of_exponent_le bo (le_max_left ..))⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      exact Submodule.subset_span ⟨(le_sup_right : sectionGradientSamples G L ≤ S)
        (Submodule.subset_span (Set.mem_range_self u)),sampleBound u⟩
  have hr : finrank K S ≤ n := (Submodule.finrank_le S).trans_eq (Module.finrank_fin_fun K)
  have one : 1 ≤ B^P := Real.one_le_rpow bo (zero_le_one.trans (ht.trans (le_max_left ..)))
  have prod : (∏ i : Fin (finrank K S), relMinimum S (i.val+1)) ≤ (B^P)^n := calc
    _ ≤ ∏ _i : Fin (finrank K S), B^P := Finset.prod_le_prod₀
      (fun i _ ↦ zero_le_one.trans (relMinimum_one_le S (by omega) i.isLt)) (fun i _ ↦
        relMinimum_le_of_rank S (zero_le_one.trans one) (i.isLt.trans_le (Submodule.finrank_mono span)))
    _ = (B^P)^finrank K S := Fin.prod_const ..
    _ ≤ _ := pow_le_pow_right₀ one hr
  rw [← sectionVertexSpace_scale s F H,sectionVertex_sampleEquations G hg H L onto,coordinateAnnihilator_height]
  calc
    _ ≤ V * (B^P)^n := (planeHeight_le_minima S).trans (mul_le_mul_of_nonneg_left prod (by positivity))
    _ ≤ B^p := by rw [← Real.rpow_mul_natCast bp.le]; exact volume B two

/-- Transfer the polynomial height estimate on H to the exact joint
height bound for H and its descended vertex that `Claim.descendedQuadricFlag` supplies to
the arithmetic displacements. -/
theorem descendedSection_vertexBound (K : Type) [Field K] [NumberField K] (n : ℕ)
    {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ (F : Poly K n) (H : Submodule K (Vec K n)),
      F.IsHomogeneous 3 → planeHeight H ≤ c*coeffHeight F^u →
      ∃ E : Submodule K (Vec K n),
        (baseSpace E : Set _) = sectionVertex (geometric F) (baseSpace H) ∧
        max (planeHeight H) (planeHeight E) ≤ C*coeffHeight F^p := by
  let A := u+1
  have hA : 1 ≤ A := by dsimp [A]; linarith
  obtain ⟨p,one,height⟩ := sectionVertex_height K n A
  let e := max A p
  let M := 2+c
  have mTwo : 2 ≤ M := by dsimp [M]; linarith
  have hm : 0 < M := by linarith
  refine ⟨M^e,e,Real.rpow_pos_of_pos hm _,(zero_lt_one.trans_le hA).trans_le (le_max_left ..),?_⟩
  intro F H hom small
  let B := M*coeffHeight F
  have unit : 1 ≤ coeffHeight F := Height.one_le_mulHeight _
  have big : 2 ≤ B := mTwo.trans (le_mul_of_one_le_right hm.le unit)
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have fB : coeffHeight F ≤ B := le_mul_of_one_le_left (zero_le_one.trans unit) (by linarith)
  have cB : c ≤ B := (show c ≤ M by dsimp [M]; linarith).trans (le_mul_of_one_le_right hm.le unit)
  have hB : planeHeight H ≤ B^A := small.trans <| calc
    _ ≤ B*(B^u) := mul_le_mul cB (Real.rpow_le_rpow (zero_le_one.trans unit) fB hu.le)
      (Real.rpow_nonneg (zero_le_one.trans unit) _) bp.le
    _ = B^A := by dsimp only [A]; rw [Real.rpow_add bp,Real.rpow_one,mul_comm]
  refine ⟨sectionVertexSpace F H,congrArg SetLike.coe (sectionVertex_baseChange F hom H),?_⟩
  have jE := height B big F H hom (fB.trans (by simpa using Real.rpow_le_rpow_of_exponent_le bo hA)) hB
  rw [← Real.mul_rpow hm.le (zero_le_one.trans unit)]
  exact max_le (hB.trans (Real.rpow_le_rpow_of_exponent_le bo (le_max_left ..)))
    (jE.trans (Real.rpow_le_rpow_of_exponent_le bo (le_max_right ..)))

end DimensionGrowth
