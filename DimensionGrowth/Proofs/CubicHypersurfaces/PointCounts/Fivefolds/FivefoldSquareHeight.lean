/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights

/-! A cubic polar which is a square on a linear section bounds the
Plücker height of its double hyperplane in the original coordinates.
Only the rows cutting out the section need archimedean bounds. -/

public noncomputable section
open Matrix Module MvPolynomial NumberField
namespace DimensionGrowth

theorem polarSquare_kernelHeight (K : Type) [Field K] [NumberField K] (n s : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (A : Matrix (Fin s) (Fin n) K) (L : Fin s → ℝ)
      (i : Fin s) (j : Fin n) (c : K), F.IsHomogeneous 3 → LinearIndependent K A.row →
      (∀ h, 1 ≤ L h) → (∀ h, h ≠ i → A.row h ∈ integralBox K n (L h)) → c ≠ 0 →
      (∀ x, (∀ h, h ≠ i → A.mulVec x h = 0) → eval x (pderiv j F) = c*(A.mulVec x i)^2) →
      planeHeight (LinearMap.ker A.mulVecLin)^2 ≤ C*coeffHeight F*(cofactorWidth L i)^2 := by
  classical
  obtain ⟨D,hD,polarBound⟩ := cubicPolar_width K n
  obtain ⟨a,ha,balance⟩ := cubicFrame_balanceCoefficients K
  let T := max 1 (((s*s.factorial:ℕ):ℝ)^finrank ℚ K)
  have ht : 1 ≤ T := le_max_left ..
  refine ⟨D*a*T^2,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD ha) (one_le_pow₀ ht),?_⟩
  intro F A L i j c hom ind unit rows nc restrict
  obtain ⟨b,coeffs⟩ := balance n F
  let W := cofactorWidth L i
  have hw : 1 ≤ W := Finset.one_le_prod₀ fun h _ ↦ unit h
  let e : Vec K n := Pi.single j 1
  have boxe : e ∈ integralBox K n 1 := by
    constructor
    · intro h; by_cases eq : h = j <;> simp [e,eq,Pi.single_eq_of_ne,isIntegral_one,isIntegral_zero]
    · intro h v; by_cases eq : h = j <;> simp [e,eq,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
  have hh : ((b:K) • F).IsHomogeneous 3 := by simpa only [smul_eq_C_mul] using hom.C_mul (b:K)
  let E := (D*a*T^2)*coeffHeight F*W^2
  have he : 1 ≤ E := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hD ha) (one_le_pow₀ ht)) (Height.one_le_mulHeight _)) (one_le_pow₀ hw)
  have bounded (p : Fin s → Fin n) : integralWidth (((b:K)*c)*(rowMinor A p)^2) E := by
    let x := frameCofactorLift A p i
    have small := frameCofactorLift_exceptRow A L unit p i rows
    have bx : x ∈ integralBox K n (T*W) := ⟨small.1, fun h v ↦ (small.2 h v).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hw))⟩
    have value (h) : A.mulVec x h = rowMinor A p*(Pi.single i 1 : Vec K s) h :=
      congrFun (frameCofactorLift_image A p i) h
    have square := restrict x (fun h ne ↦ by rw [value,Pi.single_eq_of_ne ne,mul_zero])
    rw [value,Pi.single_eq_same,mul_one] at square
    have bound := polarBound _ hh (H := a*coeffHeight F) (mul_nonneg (zero_le_one.trans ha) (Height.mulHeight_pos _).le)
      (mul_nonneg (zero_le_one.trans ht) (zero_le_one.trans hw)) zero_le_one coeffs x e bx boxe
    have axial : polar ((b:K) • F) e = C (b:K)*pderiv j F := by
      simp [polar,e,Pi.single_apply,smul_eq_C_mul,Derivation.leibniz,Finset.sum_ite_eq']
    rw [axial,map_mul,eval_C,square] at bound
    have cost : D*(a*coeffHeight F)*(T*W)^2*1 = E := by dsimp only [E]; ring
    rw [← cost]
    simpa only [mul_assoc] using bound
  have height := height_of_integralWidth (fun p ↦ ((b:K)*c)*(rowMinor A p)^2) he bounded
  change Height.mulHeight (((b:K)*c) • (rowMinor A)^2) ≤ E at height
  rw [Height.mulHeight_smul_eq_mulHeight _ (mul_ne_zero b.ne_zero nc), Height.mulHeight_pow] at height
  rwa [commonKernel_planeHeight A ind]

end DimensionGrowth
