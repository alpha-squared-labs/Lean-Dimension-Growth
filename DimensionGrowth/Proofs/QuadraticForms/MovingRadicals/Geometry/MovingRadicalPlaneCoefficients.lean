/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalCompatibilityPolynomial
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomialValues
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The degree-one and reciprocal Laurent coefficients on a rank-six
principal chart, with their denominator cleared in the direction variable. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] {N : ℕ}

def rayLinearForm (Q : Pencil k 6) (v : Vec k 6) (l : Vec k 2) : Poly k 2 :=
  let B := pencilPolynomial Q
  MvPolynomial.C 2*B.det*(∑ i,MvPolynomial.C (l i)*X i)-
    ∑ i,Q.b i*∑ j,B.adjugate i j*MvPolynomial.C (v j)

def rayInverseForm (Q : Pencil k 6) (v : Vec k 6) : Poly k 2 :=
  ∑ i,MvPolynomial.C (v i)*∑ j,(pencilPolynomial Q).adjugate i j*MvPolynomial.C (v j)

theorem rayCoefficient_degrees (Q : Pencil k 6) (v : Vec k 6) (l : Vec k 2) :
    (rayLinearForm Q v l).IsHomogeneous 7 ∧ (rayInverseForm Q v).IsHomogeneous 5 := by
  let B := pencilPolynomial Q
  have ent (i j : Fin 6) : (B i j).IsHomogeneous 1 := by
    simp only [B,pencilPolynomial,Matrix.of_apply]
    rw [mul_comm (X 0),mul_comm (X 1)]
    exact ((isHomogeneous_X k _).C_mul _).add ((isHomogeneous_X k _).C_mul _)
  have adj (i j : Fin 6) : (B.adjugate i j).IsHomogeneous 5 := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have sign : ((-1:Poly k 2)^(j.val+i.val))=MvPolynomial.C ((-1:k)^(j.val+i.val)) := by simp
    rw [sign]
    exact (detHom _ (fun _ _ ↦ ent _ _)).C_mul _
  have row (i : Fin 6) : (∑ j,B.adjugate i j*MvPolynomial.C (v j)).IsHomogeneous 5 :=
    IsHomogeneous.sum _ _ _ (fun j _ ↦ by rw [mul_comm];exact (adj i j).C_mul _)
  exact ⟨(((detHom B ent).C_mul 2).mul (IsHomogeneous.sum _ _ _ (fun i _ ↦ (isHomogeneous_X k i).C_mul (l i)))).sub
    (IsHomogeneous.sum _ _ _ (fun i _ ↦ (Q.bquad i).mul (row i))),IsHomogeneous.sum _ _ _ (fun i _ ↦ (row i).C_mul _)⟩

theorem rayCoefficient_values (Q : Pencil k 6) (v : Vec k 6) (l t : Vec k 2) :
    let A := Q.matrix t
    let b := fun i ↦ eval t (Q.b i)
    eval t (rayLinearForm Q v l)=2*A.det*dot l t-dot b (A.adjugate *ᵥ v) ∧
    eval t (rayInverseForm Q v)=dot v (A.adjugate *ᵥ v) := by
  intro A b
  have det : eval t (pencilPolynomial Q).det=A.det := by rw [RingHom.map_det,eval_matrix]
  have adj (i j : Fin 6) : eval t ((pencilPolynomial Q).adjugate i j)=A.adjugate i j := by
    have ev := (eval t).map_adjugate (pencilPolynomial Q)
    rw [eval_matrix] at ev
    change (eval t).mapMatrix (pencilPolynomial Q).adjugate i j=(Q.matrix t).adjugate i j
    exact congrArg (fun M : Mat k 6 ↦ M i j) ev
  simp only [rayLinearForm,rayInverseForm,map_sub,map_mul,map_sum,eval_C,eval_X,det,adj]
  exact ⟨rfl,rfl⟩

theorem principalRayLift (A : Mat k N) (I : Fin 6 ↪ Fin N) (rank : A.rank=6) (minor : (A.submatrix I I).det≠0)
    (v : Vec k N) (mem : v∈A.mulVecLin.range) :
    let B := A.submatrix I I
    A *ᵥ binaryColumnMap I (B.det⁻¹ • (B.adjugate *ᵥ (v ∘ I)))=v := by
  intro B
  have read (y : Vec k 6) : A *ᵥ binaryColumnMap I y=(A.submatrix id I) *ᵥ y := binaryColumnMap_mulVec I id A y
  rw [read,mulVec_smul,←(principalCompatibility A I rank minor v).mp mem,
    smul_smul,inv_mul_cancel₀ minor,one_smul]

/-- Any lifts under the singular member give the same linear and
inverse coefficients as the denominator-cleared principal forms. -/
theorem liftedRayCoefficients [NeZero (2:k)] (P : Pencil k N) (I : Fin 6 ↪ Fin N) (t : Vec k 2)
    (rk : (P.matrix t).rank=6) (minor : ((P.matrix t).submatrix I I).det≠0) (v : Vec k N) (l : Vec k 2)
    (b y : Vec k N) (hb : (P.matrix t)*ᵥb=fun i ↦ eval t (P.b i)) (hy : (P.matrix t)*ᵥy=v) :
    let Q := principalPencil P I
    let δ := (Q.matrix t).det
    eval t (rayLinearForm Q (v ∘ I) l)=2*δ*(dot l t-dot b v/2) ∧
    eval t (rayInverseForm Q (v ∘ I))=δ*quad (P.matrix t) y := by
  intro Q δ
  let A := P.matrix t
  let B := A.submatrix I I
  let Y := B.adjugate *ᵥ (v ∘ I)
  let J := binaryColumnMap (k:=k) I
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have hy' : A *ᵥ J (δ⁻¹ • Y)=v := principalRayLift A I rk minor v ⟨y,hy⟩
  have mult : A *ᵥ J Y=δ • v := by
    rw [←hy',←mulVec_smul,←map_smul,smul_smul,mul_inv_cancel₀ (show δ≠0 from minor),one_smul]
  have coord (c : Vec k N) : ((A *ᵥ c) ∘ I) ⬝ᵥ Y=δ*dot c v := by
    rw [←binaryColumnMap_dot I (A *ᵥ c) Y,dotProduct_comm,sym.dotProduct_mulVec_comm,mult,dotProduct_smul]
    rfl
  obtain ⟨lin,rec⟩ := rayCoefficient_values Q (v ∘ I) l t
  have bh : (fun i ↦ eval t (Q.b i))=(A *ᵥ b) ∘ I := by rw [hb];rfl
  rw [lin,rec,bh]
  change 2*δ*dot l t-((A *ᵥ b) ∘ I) ⬝ᵥ Y=_ ∧ (v ∘ I) ⬝ᵥ Y=_
  rw [coord b,←hy,coord y]
  refine ⟨?_,by rw [←hy];rfl⟩
  field_simp

end DimensionGrowth.MovingRadical
