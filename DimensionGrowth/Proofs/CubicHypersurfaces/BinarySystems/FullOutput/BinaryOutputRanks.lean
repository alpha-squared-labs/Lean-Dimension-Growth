/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputHeightBudget
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Classifying the zero and one-dimensional images of the tangential
binary Hessian on the original hyperplane section in the quadric-span count in effective rank eight. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ} {F : Poly k n} {S H : Submodule k (Vec k n)}

/-- Coordinates on the image of the polar tensor. The columns of Q
are independent, and the coefficient map is onto on the original S. -/
theorem BinaryOutputCoordinates.imageBasis (P : BinaryOutputCoordinates F S H) {r : ℕ}
    (rank : finrank k P.output.range=r) :
    ∃ (u : S →ₗ[k] Vec k r) (Q : Matrix (Fin 3) (Fin r) k),
      Function.Surjective u ∧ Function.Injective Q.mulVec ∧ ∀ s, Q *ᵥ u s=P.output s := by
  let b := (finBasisOfFinrankEq k P.output.range rank).equivFun
  let u := b.toLinearMap.comp P.output.rangeRestrict
  let T := P.output.range.subtype.comp b.symm.toLinearMap
  refine ⟨u,T.toMatrix',b.surjective.comp P.output.surjective_rangeRestrict,?_,?_⟩
  · intro x y eq
    rw [T.toMatrix'_mulVec,T.toMatrix'_mulVec] at eq
    exact b.symm.injective (Subtype.val_injective eq)
  · intro s
    rw [T.toMatrix'_mulVec]
    exact congrArg Subtype.val (b.symm_apply_apply (P.output.rangeRestrict s))

theorem BinaryOutputCoordinates.zero_iff (P : BinaryOutputCoordinates F S H) :
    finrank k P.output.range=0 ↔ S ≤ sectionVertexSpace F H := by
  rw [Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
  exact ⟨fun zero s hs ↦ (P.output_kernel ⟨s,hs⟩).mp (by rw [zero]; rfl),
    fun inside ↦ LinearMap.ext fun s ↦ (P.output_kernel s).mpr (inside s.property)⟩

private theorem binarySymmetricEntries_smul (a : k) (t : Vec k 3) :
    binarySymmetricEntries (a • t)=a • binarySymmetricEntries t := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Over the field of the flag, a line of nonzero binary outputs
is generated either by a nonsingular form or by a square up to scalar.
The alternatives use the same original section and span. -/
theorem BinaryOutputCoordinates.rankOne_of_odd [NeZero (2:k)] (P : BinaryOutputCoordinates F S H)
    (hom : F.IsHomogeneous 3) {A : Submodule k (Vec k n)} {R : ℕ} (flag : normalFlag F A S H R)
    (width : finrank k S+2=finrank k H) (rank : finrank k P.output.range=1) :
    oneBinaryOutput F (S ⊓ sectionVertexSpace F H) S H ∨ nonzeroSquareOutput F S H := by
  obtain ⟨u,Q,onto,inj,eq⟩ := P.imageBasis rank
  let φ := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 1 ↦ k) 0).comp u
  let M := binarySymmetricEntries (Q.col 0)
  have coord (s : S) : P.output s=φ s • Q.col 0 := by
    rw [← eq]
    ext i
    simp [mulVec,dotProduct,φ,mul_comm]
  have pair (s : S) (w v : H) :
      w.val ⬝ᵥ hessian F s.val *ᵥ v.val=φ s*(P.normal w ⬝ᵥ M *ᵥ P.normal v) := by
    rw [P.tensor,coord,binarySymmetricEntries_smul,smul_mulVec,dotProduct_smul]
    rfl
  by_cases singular : M.det=0
  · right
    obtain ⟨t,nt,mt⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
    obtain ⟨v,hv⟩ := P.normal_surjective t
    have outside : v.val ∉ S := fun h ↦ nt (hv.symm.trans ((P.normal_kernel v).mpr h))
    obtain ⟨p,ph,f,fp,_,values⟩ := normalFlag_binaryKernel_squareOutputs_of_odd hom flag width v.property outside
      (fun w hw s hs ↦ (pair ⟨s,hs⟩ ⟨w,hw⟩ v).trans (by rw [hv,mt,dotProduct_zero,mul_zero]))
    refine ⟨p,ph,f,fp,values,?_⟩
    by_contra! inactive
    have zero := P.zero_iff.mpr (fun s hs ↦ ⟨flag.2.1 hs,fun x hx ↦
      (values s hs x hx).trans (by rw [inactive s hs,mul_zero])⟩)
    omega
  obtain ⟨v,hv⟩ := onto (fun _ ↦ 1)
  have one : φ v=1 := congrFun hv 0
  let ψ := (2:k)⁻¹ • φ
  have two : (2:k)≠0 := NeZero.ne _
  have psi (s : S) : ψ s=(2:k)⁻¹*φ s := rfl
  refine Or.inl ⟨inf_le_left,flag.2.1,flag.2.2.1,P.normal,ψ,M,P.normal_surjective,?_,?_,singular,
    P.normal_kernel,?_,?_⟩
  · intro zero
    have hz : ψ v=0 := DFunLike.congr_fun zero v
    rw [psi,one,mul_one] at hz
    exact inv_ne_zero two hz
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro s
    rw [psi,mul_eq_zero,or_iff_right (inv_ne_zero two)]
    have coeff : φ s=0 ↔ u s=0 := ⟨fun h ↦ funext (fun i ↦ by fin_cases i; exact h),fun h ↦ congrFun h 0⟩
    have kernel : u s=0 ↔ P.output s=0 := by rw [← eq s,← Q.mulVec_zero,inj.eq_iff]
    exact coeff.trans (kernel.trans ((P.output_kernel s).trans (and_iff_right s.property).symm))
  · intro s x
    have diag : x.val ⬝ᵥ hessian F s.val *ᵥ x.val=2*eval x.val (polar F s.val) := by
      rw [← cubicHessianMap_apply hom]
      exact (quadricHessian_spec (cubicPolar_homogeneous hom s.val)).2.2 _
    have h := diag.symm.trans (pair s x x)
    change eval x.val (polar F s.val)=((2:k)⁻¹*φ s)*(P.normal x ⬝ᵥ M *ᵥ P.normal x)
    apply (mul_right_inj' two).mp
    rw [←mul_assoc,←mul_assoc,mul_inv_cancel₀ two,one_mul]
    exact h

theorem BinaryOutputCoordinates.rankOne [CharZero k] (P : BinaryOutputCoordinates F S H)
    (hom : F.IsHomogeneous 3) {A : Submodule k (Vec k n)} {R : ℕ} (flag : normalFlag F A S H R)
    (width : finrank k S+2=finrank k H) (rank : finrank k P.output.range=1) :
    oneBinaryOutput F (S ⊓ sectionVertexSpace F H) S H ∨ nonzeroSquareOutput F S H :=
  BinaryOutputCoordinates.rankOne_of_odd P hom flag width rank

end DimensionGrowth
