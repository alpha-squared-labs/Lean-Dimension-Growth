/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeLow
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRank
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightHessianBlock
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! At zero normal displacement the remaining cross block reads the
coefficient displacement and the two pencil images of the binary shift. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.MovingEightOpposite
open MovingEightHessian
variable {k : Type} [Field k]

def kernelMatrix (P : Pencil k 2) (h : Vec k 8) : Matrix (Fin 3) (Fin 2) k :=
  let d : Vec k 2 := ![h 6,h 7]
  !![h 0,h 1; 2*(P.M₀ *ᵥ d) 0,2*(P.M₁ *ᵥ d) 0; 2*(P.M₀ *ᵥ d) 1,2*(P.M₁ *ᵥ d) 1]

private def scalars : Fin 3 → Fin 8 := ![2,3,4]
private def parameters : Fin 2 → Fin 8 := ![0,1]

set_option maxHeartbeats 700000 in
private theorem secondary_blocks (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (z : Vec k 8)
    (p₀ : z 0=0) (p₁ : z 1=0) :
    let A := hessian (equation P b H) z
    A.submatrix scalars parameters=kernelMatrix P (coefficientFrame z) ∧
    (∀ i j,A (scalars i) (scalars j)=0) := by
  intro A
  have dB (i j) : constantCoeff (pderiv j (P.b i))=0 := by
    simpa using (show (pderiv j (P.b i)).IsHomogeneous 1 from (P.bquad i).pderiv).eval_smul (0:k) 0
  have zz : (![0,0] : Vec k 2)=0 := by funext i; fin_cases i <;> rfl
  have s₀ := P.sym₀.apply (0 : Fin 2) 1
  have s₁ := P.sym₁.apply (0 : Fin 2) 1
  constructor
  · ext i j
    change hessian (equation P b H) z (scalars i) (parameters j)=_
    rw [←(hessian_isSymm (equation P b H) z).apply]
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [hessian,equation,member,scalars,parameters,
      coefficientFrame,kernelMatrix,pderiv_X,Pi.single_apply,binary_away,binary_zero,binary_one,evalBinary,p₀,p₁,
      zz,dB,s₀,s₁,mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp (disch := decide) [A,hessian,equation,member,scalars,pderiv_X,
      Pi.single_apply,binary_away,p₀,p₁]

variable [Infinite k] [NeZero (2:k)]

omit [NeZero (2:k)] in
/-- The opposite rank at p=0 bounds twice the rank of the original
three-by-two map from t to the scalar and the two pencil coordinates. -/
theorem kernel_rank {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (model : ∀ a y, eval (Fin.append a y) F =
      dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y)
    (h : Vec k 8) (p₀ : h 3=0) (p₁ : h 4=0) : 2*(kernelMatrix P h).rank ≤ (hessian F h).rank := by
  let z := coefficientFrame.symm h
  obtain ⟨mix,zero⟩ := secondary_blocks P b H z p₀ p₁
  let e : Fin 0 → Fin 8 := Fin.elim0
  have cap := bordered_rank (hessian (equation P b H) z) (hessian_isSymm ..) scalars parameters e zero
    (fun _ j ↦ Fin.elim0 j)
  rw [mix,show coefficientFrame z=h from coefficientFrame.apply_symm_apply _,←normalized_equation P b H model,
    cubicHessian_rank_surjectivePullback _ coefficientFrame.surjective hom,
    show coefficientFrame.toLinearMap z=h from coefficientFrame.apply_symm_apply _] at cap
  omega

/-- At polar rank at most two a nonzero normal direction annihilates
the coefficient displacement and sends the binary shift to zero under its pencil member. -/
theorem low_kernel_direction {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (all : ∀ p : Vec k 2,p≠0 → P.matrix p≠0) (b : Fin 2 → Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2) (H : Poly k 2)
    (model : ∀ a y, eval (Fin.append a y) F = dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y)
    (h : Vec k 8) (small : (hessian F h).rank≤2) :
    h 3=0 ∧ h 4=0 ∧ h 5=0 ∧ ∃ q : Vec k 2,q≠0 ∧ dot ![h 0,h 1] q=0 ∧ P.matrix q *ᵥ ![h 6,h 7]=0 := by
  obtain ⟨p,r,w⟩ := rank_two_support hom P all b hb H model h small
  refine ⟨p,r,w,?_⟩
  let L := (kernelMatrix P h).mulVecLin
  have cap := kernel_rank hom P b H model h p r
  have dims := L.finrank_range_add_finrank_ker
  rw [show finrank k L.range=(kernelMatrix P h).rank from finrank_range_mulVecLin _,finrank_fin_fun] at dims
  obtain ⟨q,nq⟩ := (finrank_pos_iff_exists_ne_zero (R:=k) (M:=L.ker)).mp (by omega)
  have vanish : kernelMatrix P h *ᵥ q.val=0 := q.property
  refine ⟨q.val,fun z ↦ nq (Subtype.ext z),?_,?_⟩
  · exact congrFun vanish 0
  funext i
  have row : 2*(P.matrix q.val *ᵥ ![h 6,h 7]) i=0 := by
    fin_cases i
    · have eq := congrFun vanish 1
      simp [kernelMatrix,Pencil.matrix,mulVec,dotProduct,Fin.sum_univ_two,-mul_eq_zero] at eq ⊢
      linear_combination eq
    · have eq := congrFun vanish 2
      simp [kernelMatrix,Pencil.matrix,mulVec,dotProduct,Fin.sum_univ_two,-mul_eq_zero] at eq ⊢
      linear_combination eq
  exact (mul_eq_zero.mp row).resolve_left (NeZero.ne (2:k))

end DimensionGrowth.MovingEightOpposite
