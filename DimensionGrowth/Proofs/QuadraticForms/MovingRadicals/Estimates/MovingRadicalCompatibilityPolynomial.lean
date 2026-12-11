/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalNormalPolynomials
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPairCentreCount
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomials
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomialValues
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Equations for actual tangent compatibility on a principal chart.
Clearing the principal determinant yields ground-field polynomials in
the original parameters, the centre and the scalar inverse. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] {N r : ℕ}

theorem principalCompatibility (A : Mat k N) (I : Fin r ↪ Fin N) (rk : A.rank=r)
    (minor : (A.submatrix I I).det≠0) (v : Vec k N) :
    let B := A.submatrix I I
    let C := A.submatrix id I
    v∈A.mulVecLin.range ↔ B.det • v=C *ᵥ (B.adjugate *ᵥ (v ∘ I)) := by
  intro B C
  rw [←principalColumnRange A I rk minor]
  constructor
  · rintro ⟨y,rfl⟩
    change B.det • (C *ᵥ y)=C *ᵥ (B.adjugate *ᵥ (B *ᵥ y))
    rw [mulVec_mulVec y B.adjugate B,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul]
  · intro eq
    refine ⟨B.det⁻¹ • (B.adjugate *ᵥ (v ∘ I)),?_⟩
    change C *ᵥ _=v
    rw [mulVec_smul,←eq,smul_smul,inv_mul_cancel₀ minor,one_smul]

/-- The arbitrary original frequency is the tangent frequency translated
by the gradient and divided by the nonzero scalar; multiplying it back
does not affect membership in the tangent image. -/
def principalCompatibilityForm (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)) (i : Fin N) :
    Poly k (normalBaseArity N+4) :=
  let B := pencilPolynomial (principalPencil P I)
  rename (tIx N) B.det*tangentLinear F P i-
    ∑ j : Fin r,rename (tIx N) (pencilPolynomial P i (I j))*
      ∑ k' : Fin r,rename (tIx N) (B.adjugate j k')*tangentLinear F P (I k')

theorem principalCompatibilityForm_degree (P : Pencil k N) (I : Fin r ↪ Fin N) {F : Poly k (N+2)}
    (hom : F.IsHomogeneous 3) (i : Fin N) : (principalCompatibilityForm P I F i).totalDegree≤r+9 := by
  let Q := principalPencil P I
  let B := pencilPolynomial Q
  have ds : (normalScalar k N).totalDegree≤1 := (totalDegree_add ..).trans (by simp)
  have dr : (rho k N).totalDegree≤2 := (totalDegree_mul ..).trans (by simp)
  have dd : (1-rho k N).totalDegree≤2 := (totalDegree_sub ..).trans (max_le (by simp) dr)
  have du : (u k N).totalDegree≤5 := (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le ..).trans ds) dr)) dd)
  have dg (j) : (grad F j).totalDegree≤2 := (totalDegree_rename_le ..).trans ((totalDegree_pderiv_le ..).trans (by have d := hom.totalDegree_le;omega))
  have dy (j) : (tangentLinear F P j).totalDegree≤8 := (totalDegree_add ..).trans (max_le
    ((totalDegree_rename_le ..).trans ((P.bquad j).totalDegree_le.trans (by decide)))
    ((totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X _).le ((totalDegree_add ..).trans
      (max_le ((totalDegree_X _).le.trans (by decide)) ((totalDegree_mul ..).trans (Nat.add_le_add du (dg _))))))))
  have det : B.det.totalDegree≤r := by simpa using totalDegree_det_le (entry_degree Q)
  have adj (a b : Fin r) : (B.adjugate a b).totalDegree≤r := by
    cases r with
    | zero => exact a.elim0
    | succ r =>
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      apply (totalDegree_mul ..).trans
      have sign : ((-1:Poly k 2)^(b.val+a.val)).totalDegree=0 := by simpa using totalDegree_C (σ:=Fin 2) ((-1:k)^(b.val+a.val))
      rw [sign,zero_add];apply le_trans _ (Nat.le_succ r)
      simpa using totalDegree_det_le (M:=B.submatrix b.succAbove a.succAbove) (fun j i ↦ entry_degree Q _ _)
  apply (totalDegree_sub ..).trans (max_le _ _)
  · exact (totalDegree_mul ..).trans ((Nat.add_le_add ((totalDegree_rename_le ..).trans det) (dy _)).trans (by omega))
  · apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul ..).trans
    exact (Nat.add_le_add ((totalDegree_rename_le ..).trans (entry_degree P _ _)) (totalDegree_finsetSum_le fun k' _ ↦
      (totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le ..).trans (adj _ _)) (dy _)))).trans (by omega)

/-- Evaluation uses an arbitrary last coordinate, so the compatibility
equations specialize to a closed locus in the two physical normal coordinates. -/
theorem principalCompatibilityForm_eval (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)) (a : Vec k 2)
    (h : Vec k (N+2)) (v : Vec k N) (t : Vec k 2) (e : k) (i : Fin N) :
    let σ := a 0+a 1
    let ν := v+pairScale a • front (n:=2) (gradientAt F h)
    let y := (fun j ↦ eval t (P.b j))+σ⁻¹ • ν
    let B := (P.matrix t).submatrix I I
    eval (Fin.append (normalParameter a h v) (Fin.append t ![σ⁻¹,e])) (principalCompatibilityForm P I F i)=
      B.det*y i-((P.matrix t).submatrix id I *ᵥ (B.adjugate *ᵥ (y ∘ I))) i := by
  intro σ ν y B
  let z := Fin.append (normalParameter a h v) (Fin.append t ![σ⁻¹,e])
  have rhoEq : eval z (rho k N)=a 1/σ := by
    simp [rho,z,normalParameter,aIx,div_eq_mul_inv,-Fin.natAdd_eq_addNat]
    exact Or.inl rfl
  have uEq : eval z (u k N)=pairScale a := by
    have sig : eval z (sigma k N)=σ := by simp [z,sigma,eval_rename,Function.comp_def,normalScalar_eval,σ,-Fin.natAdd_eq_addNat]
    simp only [u,map_mul,map_sub,map_one,sig,rhoEq];rfl
  have gEq (j) : eval z (grad F j)=gradientAt F h j := by
    simp [grad,z,normalParameter,hIx,eval_rename,Function.comp_def,gradientAt,-Fin.natAdd_eq_addNat]
  have tEq (j) : z (tIx N j)=t j := by simp [z,tIx,-Fin.natAdd_eq_addNat]
  have vEq (j) : z (vIx N j)=v j := by simp [z,normalParameter,vIx,-Fin.natAdd_eq_addNat]
  have invEq : z ((2:Fin 4).natAdd (normalBaseArity N))=σ⁻¹ := by simp [z,-Fin.natAdd_eq_addNat];rfl
  have bEq (j) : eval z (tangentLinear F P j)=y j := by
    simp only [tangentLinear,map_add,map_mul,uEq,gEq,eval_rename,Function.comp_def,eval_X,tEq,vEq,invEq];rfl
  let Q := principalPencil P I
  have mat (q : Vec k 2) : Q.matrix q=(P.matrix q).submatrix I I := rfl
  have det : eval t (pencilPolynomial Q).det=B.det := by rw [RingHom.map_det,eval_matrix,mat]
  have adj (u v : Fin r) : eval t ((pencilPolynomial Q).adjugate u v)=B.adjugate u v := by
    have read := (eval t).map_adjugate (pencilPolynomial Q)
    rw [eval_matrix,mat] at read
    exact congrFun (congrFun read u) v
  have entry (i j) : eval t (pencilPolynomial P i j)=(P.matrix t) i j := congrFun (congrFun (eval_matrix P t) i) j
  change eval z _=_
  simp only [principalCompatibilityForm,map_sub,map_mul,map_sum,eval_rename,Function.comp_def,tEq,bEq,show principalPencil P I=Q from rfl,det,adj,entry]
  rfl

end DimensionGrowth.MovingRadical
