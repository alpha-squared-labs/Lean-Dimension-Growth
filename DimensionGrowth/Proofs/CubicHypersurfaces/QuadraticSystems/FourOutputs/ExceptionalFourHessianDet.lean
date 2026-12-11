/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourPolars
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-! In the effective eight-coordinate presentation of `Claim.exceptionalFourOutputModel` the two
hyperplanes have different multiplicities in the Hessian determinant. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.ExceptionalFour
variable {k : Type} [Field k] [Infinite k] [NeZero (2:k)]

/-- The multiplicities two and six hold for every residual cubic, including
in positive characteristic different from two. The constant absorbs the
two changes of basis from the original eight coordinates. -/
theorem hessianDet_factor (F : Poly k 8) (hom : F.IsHomogeneous 3) (G : Poly k 4) (hg : G.IsHomogeneous 3)
    (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (output (e h).2)+eval (e h).2 G) :
    ∃ a : k,a≠0 ∧ ∀ h,(hessian F h).det=a*((e h).2 0)^2*((e h).2 1)^6 := by
  let free (i : Fin 4) := e.symm (Pi.single i 1,0)
  let normalDir (i : Fin 4) := e.symm (0,Pi.single i 1)
  let P : Mat k 8 := Matrix.of (Fin.append free normalDir)
  let Q : Mat k 8 := Matrix.of (Fin.append normalDir free)
  let M := normal G hg
  have model (x) : eval x F=dot (e x).1 (M.mapValue (e x).2)+eval (e x).2 M.residual := by rw [normal_value];exact form x
  have mixed (h) (i : Fin 4) (t : Vec k 8) : t ⬝ᵥ hessian F h *ᵥ free i=
      (jacobian (forms k) (e h).2 *ᵥ (e t).2) i :=
    normalModel_freeHessianColumn M F hom e model h i t
  have block (h : Vec k 8) : P.det*(hessian F h).det*Q.det=(4*(e h).2 0*(e h).2 1^3)^2 := by
    let H := hessian F h
    let J := jacobian (forms k) (e h).2
    let B := P*(H*Qᵀ)
    let τ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
    have entry (i j : Fin 8) : B i j=P i ⬝ᵥ H *ᵥ Q j := rfl
    have cross (i j : Fin 4) : normalDir j ⬝ᵥ H *ᵥ free i=J i j := by
      rw [mixed];simp [normalDir,J]
    have isot (i j : Fin 4) : free i ⬝ᵥ H *ᵥ free j=0 := by rw [mixed];simp [free]
    have eq : B.submatrix τ τ=fromBlocks J 0 (B.submatrix (Fin.natAdd 4) (Fin.castAdd 4)) Jᵀ := by
      ext (i|i) (j|j)
      · change B (i.castAdd 4) (j.castAdd 4)=J i j
        rw [entry];change Fin.append free normalDir _ ⬝ᵥ H *ᵥ Fin.append normalDir free _=_
        rw [Fin.append_left,Fin.append_left,(hessian_isSymm F h).dotProduct_mulVec_comm]
        exact cross i j
      · change B (i.castAdd 4) (j.natAdd 4)=0
        rw [entry];change Fin.append free normalDir _ ⬝ᵥ H *ᵥ Fin.append normalDir free _=_
        rw [Fin.append_left,Fin.append_right];exact isot i j
      · rfl
      · change B (i.natAdd 4) (j.natAdd 4)=J j i
        rw [entry];change Fin.append free normalDir _ ⬝ᵥ H *ᵥ Fin.append normalDir free _=_
        rw [Fin.append_right,Fin.append_right];exact cross j i
    have detJ : J.det=4*(e h).2 0*(e h).2 1^3 := by
      dsimp only [J];rw [jacobian_eq,det_fin_four];simp [det_fin_two];ring
    have det := congrArg Matrix.det eq
    rw [det_submatrix_equiv_self,det_fromBlocks_zero₁₂,det_transpose,detJ] at det
    simpa only [B,det_mul,det_transpose,mul_assoc,pow_two,H] using det
  let w := e.symm (0,![1,1,0,0])
  have sample := block w
  have nonzero : (4*(e w).2 0*(e w).2 1^3:k)≠0 := by
    simp only [w,e.apply_symm_apply,one_pow,mul_one,cons_val_zero,cons_val_one]
    exact (show (4:k)=(2:k)^2 by ring) ▸ pow_ne_zero 2 (NeZero.ne _)
  have units : P.det≠0 ∧ Q.det≠0 := by
    have nz : P.det*(hessian F w).det*Q.det≠0 := sample ▸ pow_ne_zero 2 nonzero
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul nz),right_ne_zero_of_mul nz⟩
  refine ⟨(4:k)^2/(P.det*Q.det),div_ne_zero (pow_ne_zero 2 ?_) (mul_ne_zero units.1 units.2),?_⟩
  · rw [show (4:k)=(2:k)^2 by ring];exact pow_ne_zero 2 (NeZero.ne _)
  · intro h
    field_simp [units.1,units.2]
    linear_combination block h

end DimensionGrowth.ExceptionalFour
