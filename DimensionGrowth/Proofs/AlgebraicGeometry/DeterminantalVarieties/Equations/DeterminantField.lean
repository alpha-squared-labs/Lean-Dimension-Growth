/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantSingularNormal
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCyclePreservers

/-! An invertible trace normal is equivalent to the three-cycle
normal by left multiplication. The resulting six-unit calculation,
together with the two complete-ruling cases, supplies all the
geometric inputs for descent over the original residue field. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

theorem determinantField_invertibleNormalPreserver (k : Type) [Field k] [NeZero (2:k)] :
    determinantFramePreservers k 3 := by
  intro n A B N P nr pr ia ib ra rb det
  have pu : IsUnit P := Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (by simpa only [Fintype.card_fin] using pr))
  let C := determinantCycle k
  have cd : IsUnit C.det := (show C.det=1 from determinantField_cycleDet) ▸ isUnit_one
  let D := C⁻¹*P
  have du : IsUnit D := ((isUnit_iff_isUnit_det C⁻¹).mpr (isUnit_nonsing_inv_det C cd)).mul pu
  have dd := (isUnit_iff_isUnit_det D).mp du
  have cp : C*D=P := by rw [show D=C⁻¹*P from rfl,←Matrix.mul_assoc,mul_nonsing_inv C cd,one_mul]
  have pc : P*D⁻¹=C := by rw [←cp,Matrix.mul_assoc,mul_nonsing_inv D dd,mul_one]
  obtain ⟨R,left⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ib)
  let T := A.comp (R.comp (LinearMap.mulLeft k D⁻¹))
  have lift (x : Vec k n) : T (D*B x)=A x := by
    change A (R (D⁻¹*(D*B x)))=A x
    rw [←Matrix.mul_assoc,nonsing_inv_mul D dd,one_mul]
    exact congrArg A (DFunLike.congr_fun left x)
  have image (M : Mat k 3) (van : (C*M).trace=0) : ∃ x,D*B x=M := by
    have original : (P*(D⁻¹*M)).trace=0 := by rw [←Matrix.mul_assoc,pc]; exact van
    obtain ⟨x,eq⟩ := (show D⁻¹*M∈Set.range B from rb.symm ▸ original)
    exact ⟨x,by rw [eq,←Matrix.mul_assoc,mul_nonsing_inv D dd,one_mul]⟩
  have low (M : Mat k 3) (van : (C*M).trace=0) (one : M.rank≤1) : (T M).rank≤1 := by
    obtain ⟨x,rfl⟩ := image M van
    rw [rank_mul_eq_right_of_isUnit_det _ _ dd] at one
    rw [lift]
    exact (determinantField_preservesRankOne A B N P ra rb (Or.inr (by omega)) (Or.inr (by omega)) det x).mpr one
  have scale (M : Mat k 3) (van : (C*M).trace=0) : (T M).det=D.det⁻¹*M.det := by
    obtain ⟨x,rfl⟩ := image M van
    rw [lift,det x,det_mul D (B x),←mul_assoc,inv_mul_cancel₀ dd.ne_zero,one_mul]
  obtain ⟨twist,U,V,hu,hv,action⟩ := determinantField_cyclePreserver T low _ (inv_ne_zero dd.ne_zero) scale
  have inside (x : Vec k n) : (C*(D*B x)).trace=0 := by
    rw [←Matrix.mul_assoc,cp]
    exact (show B x∈{M | (P*M).trace=0} from rb ▸ Set.mem_range_self x)
  cases twist with
  | false =>
    refine ⟨false,U*D,V,hu.mul du,hv,fun x ↦ ?_⟩
    simpa only [lift,Bool.false_eq_true,ite_false,Matrix.mul_assoc] using action _ (inside x)
  | true =>
    refine ⟨true,U,Dᵀ*V,hu,((isUnit_transpose D).mpr du).mul hv,fun x ↦ ?_⟩
    simpa only [lift,Bool.true_eq,ite_true,transpose_mul,Matrix.mul_assoc] using action _ (inside x)

/-- Every effective geometric determinant model of the three specified normal ranks has a split or
Hermitian presentation in the original finite-field coordinates, in characteristic above three. -/
theorem determinantField_presentations : Claim.formsOfDeterminant := by
  apply formsOfDeterminant_of_preservers 3
  intro k _ _ large r allowed
  by_cases small : r<3
  · exact determinantField_preserverOfIncidence k large allowed
      (determinantField_projectiveExtension (determinantField_singularNormalPreservers r small))
  · have eq : r=3 := by rcases allowed with h|h|h <;> omega
    subst r
    have char := Algebra.ringChar_eq k (Alg k)
    let : NeZero (2:Alg k) := ⟨fun zero ↦ (by omega : ¬ringChar (Alg k)≤2)
      (Nat.le_of_dvd (by decide) ((ringChar.spec (Alg k) 2).mp zero))⟩
    exact determinantField_invertibleNormalPreserver _

end DimensionGrowth
