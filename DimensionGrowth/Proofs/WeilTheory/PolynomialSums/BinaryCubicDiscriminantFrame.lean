/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicHessianDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputChart

/-! The discriminant in a binary row frame has determinant weight six.
The local estimate uses the cubic Hessian on the two rows. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

def binaryHessianCoeff (F : Poly k 2) : Vec k 4 :=
  ![hessian F (Pi.single 0 1) 0 0,hessian F (Pi.single 0 1) 0 1,
    hessian F (Pi.single 1 1) 0 1,hessian F (Pi.single 1 1) 1 1]

def binaryHessianQuad (F : Poly k 2) : Mat k 2 :=
  let f := binaryHessianCoeff F
  !![2*(f 0*f 2-f 1^2),f 0*f 3-f 1*f 2;f 0*f 3-f 1*f 2,2*(f 1*f 3-f 2^2)]

def binaryFrameDiscriminant (F : Poly k 2) : k := (binaryHessianQuad F).det

omit [CharZero k] in
private theorem binaryHessianQuad_symm (F : Poly k 2) : (binaryHessianQuad F).IsSymm :=
  Matrix.IsSymm.ext (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)

omit [CharZero k] in
private theorem binaryHessianQuad_value {F : Poly k 2} (hom : F.IsHomogeneous 3) (x : Vec k 2) :
    x ⬝ᵥ binaryHessianQuad F *ᵥ x=2*(hessian F x).det := by
  obtain ⟨a,b,c,d,entries,_⟩ := binaryTensor_entries hom
  have coeff : binaryHessianCoeff F=![a,b,c,d] := by
    simp [binaryHessianCoeff,entries]
  rw [entries,binaryHessianQuad,coeff]
  simp [Matrix.det_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

private theorem binaryHessianQuad_congruence {F : Poly k 2} (hom : F.IsHomogeneous 3)
    (T : Mat k 2) :
    binaryHessianQuad (linearPullback T.mulVecLin F)=T.det^2 • (Tᵀ*binaryHessianQuad F*T) := by
  let G := linearPullback T.mulVecLin F
  have gh := homogeneous_linearPullback T.mulVecLin hom
  have diag (z : Vec k 2) : z ⬝ᵥ binaryHessianQuad G *ᵥ z=T.det^2*((T*ᵥz) ⬝ᵥ binaryHessianQuad F *ᵥ (T*ᵥz)) := by
    rw [binaryHessianQuad_value gh,binaryHessianQuad_value hom,hessian_linearPullback T.mulVecLin hom,
      Matrix.toMatrix'_mulVecLin,Matrix.mulVecLin_apply,det_mul,det_mul,det_transpose]
    ring
  have pair := polarize_restricted_quadratic (binaryHessianQuad G) (binaryHessianQuad_symm _) ⊤ T
    (binaryHessianQuad F) (binaryHessianQuad_symm _) (T.det^2) (fun z _ ↦ diag z)
  ext i j
  let e (s : Fin 2) : Vec k 2 := Pi.single s 1
  have p := pair (e i) (Submodule.mem_top) (e j) (Submodule.mem_top)
  simp only [e,mulVec_single_one,single_one_dotProduct,Matrix.col_apply] at p
  rw [p]
  simp [Matrix.mul_apply,dotProduct,Matrix.mulVec,Fin.sum_univ_two,smul_eq_mul,mul_add,mul_assoc]

/-- A linear change of the two coordinates multiplies the cubic discriminant
by the sixth power of its determinant, also for singular changes. -/
theorem binaryFrameDiscriminant_pullback {F : Poly k 2} (hom : F.IsHomogeneous 3) (T : Mat k 2) :
    binaryFrameDiscriminant (linearPullback T.mulVecLin F)=T.det^6*binaryFrameDiscriminant F := by
  simp only [binaryFrameDiscriminant,binaryHessianQuad_congruence hom,det_smul,Fintype.card_fin,det_mul,det_transpose]
  ring

theorem binaryFrameDiscriminant_ne_zero {F : Poly k 2} (hom : F.IsHomogeneous 3)
    (sf : Squarefree (geometric F)) : binaryFrameDiscriminant F≠0 := by
  obtain ⟨Q,s,nq,diag⟩ := squarefreeBinary_hessianDiscriminant hom sf
  have pair := polarize_restricted_quadratic (binaryHessianQuad F) (binaryHessianQuad_symm _) ⊤
    (1 : Mat k 2) Q s 1 (fun z _ ↦ by simpa only [one_mulVec,one_mul,diag] using binaryHessianQuad_value hom z)
  have eq : binaryHessianQuad F=Q := by
    ext i j
    have p := pair (Pi.single i 1) (Submodule.mem_top) (Pi.single j 1) (Submodule.mem_top)
    rw [one_mulVec,one_mulVec,one_mul] at p
    simpa only [mulVec_single_one,single_one_dotProduct,Matrix.col_apply] using p
  simpa only [binaryFrameDiscriminant,eq] using nq

omit [CharZero k] in
/-- Four units of tensor degree, with local cost one at every finite place. -/
theorem binaryFrameDiscriminant_local (v : AbsoluteValue k ℝ) {c T : ℝ} (hc : 1≤c)
    (cost : IsNonarchimedean v ∨ 2≤c) (F : Poly k 2) (ht : 0≤T)
    (bound : ∀ i j l : Fin 2, v (hessian F (Pi.single i 1) j l)≤T) :
    v (binaryFrameDiscriminant F)≤c^5*T^4 := by
  let f := binaryHessianCoeff F
  have h (i : Fin 4) : v (f i)≤T := by fin_cases i <;> apply bound
  have product (i j : Fin 4) : v (f i*f j)≤T^2 := by
    rw [map_mul,pow_two]
    exact mul_le_mul (h _) (h _) (v.nonneg _) ht
  have diff (i j l m : Fin 4) : v (f i*f j-f l*f m)≤c*T^2 :=
    binaryChart_subBound v hc cost _ _ (product ..) (product ..)
  have two : v (2:k)≤c := by
    simpa using binaryChart_sumBound (ι:=Fin 2) v hc (by simpa using cost) (fun _ ↦ (1:k)) (T:=1) (fun _ ↦ by simp)
  let Q := binaryHessianQuad F
  have cap (i j : Fin 2) : v (Q i j)≤c^2*T^2 := by
    have extra : c*T^2≤c^2*T^2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide)) (sq_nonneg _)
    have twice (i j l m : Fin 4) : v (2*(f i*f j-f l*f m))≤c^2*T^2 := by
      rw [map_mul]
      exact (mul_le_mul two (diff ..) (v.nonneg _) (zero_le_one.trans hc)).trans_eq (by ring)
    fin_cases i <;> fin_cases j
    · exact (show v (2*(f 0*f 2-f 1^2))≤_ by simpa only [pow_two] using twice 0 2 1 1)
    · exact (diff 0 3 1 2).trans extra
    · exact (diff 0 3 1 2).trans extra
    · exact (show v (2*(f 1*f 3-f 2^2))≤_ by simpa only [pow_two] using twice 1 3 2 2)
  have entry (i j l m : Fin 2) : v (Q i j*Q l m)≤(c^2*T^2)^2 := by
    rw [map_mul,pow_two (c^2*T^2)]
    exact mul_le_mul (cap ..) (cap ..) (v.nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  change v Q.det≤_
  rw [det_fin_two]
  exact (binaryChart_subBound v hc cost _ _ (entry ..) (entry ..)).trans_eq (by ring)

end DimensionGrowth
