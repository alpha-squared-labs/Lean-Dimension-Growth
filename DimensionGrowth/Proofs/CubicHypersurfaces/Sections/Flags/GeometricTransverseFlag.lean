/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagBorderHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.HessianFlagNormal
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The first transverse determinant estimate for flags defined over varying
finite extensions of the original number field. The constant precedes the
choice of field of definition. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

private def cubicThird {L : Type} [Field L] {n : ℕ} (F : Poly L n) (t : Fin n × Fin n × Fin n) : L :=
  quadricHessian L n (pderiv t.1 F) t.2.1 t.2.2

private theorem cubicThird_ne_zero {L : Type} [Field L] [CharZero L] {n : ℕ} {F : Poly L n}
    (hom : F.IsHomogeneous 3) (nz : F ≠ 0) : cubicThird F ≠ 0 := by
  intro zero
  have vanish (i) : pderiv i F = 0 := by
    have mat : quadricHessian L n (pderiv i F) = 0 := by
      ext j l
      exact congrFun zero (i,j,l)
    apply MvPolynomial.funext
    intro x
    have diag := (quadricHessian_spec (show (pderiv i F).IsHomogeneous 2 from hom.pderiv)).2.2 x
    rw [mat] at diag
    simpa only [map_zero] using (mul_eq_zero.mp (show 2*eval x (pderiv i F) = 0 by
      simpa [quad,dot] using diag.symm)).resolve_left (by norm_num)
  have euler := hom.sum_X_mul_pderiv
  simp only [vanish,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at euler
  exact nz ((mul_eq_zero.mp euler.symm).resolve_left (by norm_num))

private theorem cubicThird_map {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (F : Poly K n) : cubicThird (MvPolynomial.map (algebraMap K L) F) = algebraMap K L ∘ cubicThird F := by
  ext t
  change eval (0 : Vec L n) (pderiv t.2.2 (pderiv t.2.1 (pderiv t.1 _))) =
    algebraMap K L (eval (0 : Vec K n) (pderiv t.2.2 (pderiv t.2.1 (pderiv t.1 F))))
  rw [pderiv_map,pderiv_map,pderiv_map,MvPolynomial.map_eval]
  rw [show algebraMap K L ∘ (0 : Vec K n) = (0 : Vec L n) from funext fun _ ↦ map_zero _]

/-- The arithmetic cost in the squared determinant estimate over L is
bounded by a fixed integer to [L:ℚ]. All remaining factors are heights
of the original spaces and the original third derivative tensor. -/
theorem transverseFlag_fieldBound {L : Type} [Field L] [NumberField L] {n R : ℕ}
    {F : Poly L n} (hom : F.IsHomogeneous 3) (nz : F ≠ 0)
    (A S H : Submodule L (Vec L n)) (flag : normalFlag F A S H R) :
    planeHeight A^2 * planeHeight H^R ≤
      ((3*n).factorial:ℝ)^finrank ℚ L * Height.mulHeight (fun t : Fin n × Fin n × Fin n ↦
        quadricHessian L n (pderiv t.1 F) t.2.1 t.2.2)^R * planeHeight S^2 := by
  classical
  let N := coordinateAnnihilator S
  let s := finrank L N
  let basis := finBasis L N
  let W := Matrix.of fun i : Fin s ↦ (basis i : Vec L n)
  have ind : LinearIndependent L W.row := basis.linearIndependent.map' N.subtype N.ker_subtype
  have ker : LinearMap.ker W.mulVecLin = S := by
    rw [← coordinateAnnihilator_frame,show Submodule.span L (Set.range W.row) = N from subspaceBasis_span basis,
      coordinateAnnihilator_involutive]
  obtain ⟨j,nj⟩ := some_minor_ne_zero W ind
  have nw : rowMinor W ≠ 0 := fun eq ↦ nj (congrFun eq j)
  obtain ⟨y,B,Q,ny,kerH,nQ,surP,kerA,res⟩ := transverseFlag_quotientFrame hom A S H flag W ind.mulVec_surjective ker
  let p := rowMinor (fromRows W B)
  have hA : planeHeight A = Height.mulHeight p := (congrArg planeHeight kerA).symm.trans (sumRows_kernelHeight _ surP)
  have hS : planeHeight S = Height.mulHeight (rowMinor W) := (congrArg planeHeight ker).symm.trans (commonKernel_planeHeight W ind)
  have hH := hyperplane_height_le_givenNormal H y ny kerH
  let M (i) := quadricHessian L n (pderiv i F)
  let δ := flagBorderUnit L (Fin s) * Q.det * 2^R
  have nδ : δ ≠ 0 := mul_ne_zero (mul_ne_zero (flagBorderUnit_ne_zero L (Fin s)) nQ) (pow_ne_zero _ (by norm_num))
  let b (t : ((Fin s ⊕ Fin R) → Fin n) × Fin n) :=
    (fromBlocks 0 (W.submatrix id t.1) (W.submatrix id t.1)ᵀ ((M t.2).submatrix t.1 t.1)).det
  have values (t) : b t = (δ • (fun v : ((Fin s ⊕ Fin R) → Fin n) × Fin n ↦ (p^2) v.1 * (y^R) v.2)) t := by
    have eq := transverseFlag_border_identity W ind.mulVec_surjective B Q (M t.2) _ (res t.2) t.1
    change b t = _ at eq
    rw [eq]
    simp only [δ,p,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,Fintype.card_fin,mul_pow]; ring
  have indP : LinearIndependent L (fromRows W B).row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,Matrix.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp surP])
  obtain ⟨a,na⟩ := some_minor_ne_zero _ indP
  obtain ⟨i,ni⟩ := Function.ne_iff.mp ny
  have np2 : p^2 ≠ 0 := fun eq ↦ pow_ne_zero 2 na (congrFun eq a)
  have nyR : y^R ≠ 0 := fun eq ↦ pow_ne_zero R ni (congrFun eq i)
  have bh := geometricFlag_borderHeight (R := R) W nw M (cubicThird_ne_zero hom nz)
  change Height.mulHeight b ≤ _ at bh
  rw [funext values,Height.mulHeight_smul_eq_mulHeight _ nδ,Height.mulHeight_fun_mul_eq np2 nyR,
    Height.mulHeight_pow,Height.mulHeight_pow,← hA,← hS] at bh
  have size : s+(s+R) ≤ 3*n := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,dim⟩ := flag
    have ds : finrank L S + s = n := coordinateAnnihilator_rank S
    omega
  have fact : ((s+(s+R)).factorial:ℝ) ≤ (3*n).factorial := by exact_mod_cast Nat.factorial_le size
  calc _ ≤ planeHeight A^2 * Height.mulHeight y^R :=
         mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Height.mulHeight_pos _).le hH _) (sq_nonneg _)
       _ ≤ _ := bh
       _ ≤ _ := by rw [mul_right_comm _ (planeHeight S^2)]; gcongr

/-- Normalize each plane height from L back to K. A single constant applies
to every finite L/K, every cubic defined over K, and every flag and rank
over L. The cubic need only be homogeneous and nonzero. -/
theorem geometricTransverseDeterminant (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
      (F : Poly K n) (A S H : Submodule L (Vec L n)) (R : ℕ), F.IsHomogeneous 3 → F ≠ 0 →
      normalFlag (MvPolynomial.map (algebraMap K L) F) A S H R →
      let J (U : Submodule L (Vec L n)) := planeHeight U^((finrank K L:ℝ)⁻¹)
      J A * (J H)^((R:ℝ)/2) ≤ C*coeffHeight F^((R:ℝ)/2)*J S := by
  classical
  let test (t : Fin n × Fin n × Fin n) := ((aeval (R := K) (0 : Vec K n)).toLinearMap).comp
    ((pderiv t.2.2).toLinearMap.comp ((pderiv t.2.1).toLinearMap.comp (pderiv t.1).toLinearMap))
  obtain ⟨V,hV,tests⟩ := fixedPolynomialFunctionals_height test 3
  let f : ℝ := ((3*n).factorial:ℝ)^finrank ℚ K
  let C := f*V^n
  have cpos : 0 < C := mul_pos (pow_pos (by exact_mod_cast Nat.factorial_pos _) _) (pow_pos (zero_lt_one.trans_le hV) _)
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr cpos,?_⟩
  intro L _ _ _ _ F A S H R hom nz flag J
  let d := finrank K L
  have nd : d ≠ 0 := finrank_pos.ne'
  have hr : R ≤ n := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rank⟩ := flag
    have := coordinateAnnihilator_rank S
    omega
  have field := transverseFlag_fieldBound (hom.map (algebraMap K L))
    (fun h ↦ nz ((MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective) (h.trans (map_zero _).symm))) A S H flag
  change _ ≤ ((3*n).factorial:ℝ)^finrank ℚ L * Height.mulHeight (cubicThird (MvPolynomial.map (algebraMap K L) F))^R * _ at field
  have fact : ((3*n).factorial:ℝ)^finrank ℚ L = f^d := by rw [← finrank_mul_finrank ℚ K L,pow_mul]
  rw [fact,cubicThird_map,relativeTupleHeight_extension] at field
  have cap : Height.mulHeight (cubicThird F) ≤ V*coeffHeight F := tests F hom.totalDegree_le
  have hp : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have bound : planeHeight A^2 * planeHeight H^R ≤ (C*coeffHeight F^R)^d * planeHeight S^2 := by
    refine field.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    calc f^d*(Height.mulHeight (cubicThird F)^d)^R = (f*Height.mulHeight (cubicThird F)^R)^d := by rw [mul_pow f _ d,pow_right_comm (Height.mulHeight (cubicThird F)) d R]
         _ ≤ (f*(V*coeffHeight F)^R)^d := by gcongr
         _ ≤ _ := by
           rw [mul_pow V _ R,← mul_assoc f]
           exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV hr) (by positivity)) (pow_nonneg hp _)) _
  have pj (U : Submodule L (Vec L n)) : 0 ≤ J U := Real.rpow_nonneg (Height.mulHeight_pos _).le _
  have jd (U : Submodule L (Vec L n)) : (J U)^d = planeHeight U := Real.rpow_inv_natCast_pow (Height.mulHeight_pos _).le nd
  have norm : (J A)^2 * (J H)^R ≤ C*coeffHeight F^R*(J S)^2 := by
    apply le_of_pow_le_pow_left₀ nd (mul_nonneg (mul_nonneg cpos.le (pow_nonneg hp _)) (sq_nonneg _))
    simpa only [mul_pow,pow_right_comm (J A) 2 d,pow_right_comm (J H) R d,pow_right_comm (J S) 2 d,jd] using bound
  have half (x : ℝ) (hx : 0 ≤ x) : (x^((R:ℝ)/2))^2 = x^R := by
    rw [← Real.rpow_mul_natCast hx,show (R:ℝ)/2*↑(2:ℕ) = (R:ℝ) from by push_cast; ring,Real.rpow_natCast]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hp _)) (pj _))
  simpa only [mul_pow,half,Real.sq_sqrt cpos.le,hp,pj] using norm

end DimensionGrowth
