/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilCentre
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreSupports
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines

/-! The tangential gradient and its unique zero over each regular shift
direction. In the original coordinates this graph has dimension at most four. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil.ZeroCentre
variable {k : Type} [Field k] {m : ℕ}

theorem tangentGradient [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k m) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h : Vec k (m+2)) : let d := front (m:=m) (n:=2) h; let p := back (m:=m) (n:=2) h
      front (m:=m) (n:=2) (gradientAt F h)=(2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i)) := by
  intro d p
  have at0 (a : Vec k m) : eval (Fin.append a (0:Vec k 2)) F=0 := by
    have zero (i) : eval (0:Vec k 2) (P.b i)=0 := by simpa using (P.bquad i).eval_smul (0:k) 0
    have cube : eval (0:Vec k 2) P.C=0 := by simpa using P.cubic.eval_smul (0:k) 0
    simp at zero
    rw [model,cube]
    simp [Pencil.matrix,quad,dot,zero]
  funext i
  let a : Vec k m := Pi.single i 1
  let z := Fin.append a (0:Vec k 2)
  have hEq : Fin.append d p=h := Fin.append_castAdd_natAdd
  have plus : h+z=Fin.append (d+a) p := by rw [←hEq]; funext j; cases j using Fin.addCases (m:=m) (n:=2) <;> simp [z]
  have minus : h-z=Fin.append (d-a) p := by rw [←hEq]; funext j; cases j using Fin.addCases (m:=m) (n:=2) <;> simp [z]
  let M := P.matrix p
  have sy : M.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have diff := MovingEightPair.cubic_direction_difference hom h z
  have zval : eval z F=0 := at0 a
  rw [plus,minus,model,model,zval,zero_add,show dot z (gradientAt F h)=dot (gradientAt F h) z from dotProduct_comm ..] at diff
  change _=2*dot (gradientAt F h) (Fin.append a (0:Vec k 2)) at diff
  rw [dot_append (s:=m) (b:=2),show dot (back (m:=m) (n:=2) (gradientAt F h)) 0=0 from dotProduct_zero _,add_zero] at diff
  let v : Vec k m := fun j ↦ eval p (P.b j)
  change (d+a) ⬝ᵥ M *ᵥ (d+a) + v ⬝ᵥ (d+a)+eval p P.C -
    ((d-a) ⬝ᵥ M *ᵥ (d-a)+v ⬝ᵥ (d-a)+eval p P.C)=2*(front (m:=m) (n:=2) (gradientAt F h) ⬝ᵥ a) at diff
  simp only [mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
    sy.dotProduct_mulVec_comm (x:=d) (y:=a),a,single_one_dotProduct,dotProduct_single_one] at diff
  change front (m:=m) (n:=2) (gradientAt F h) i=2*(M *ᵥ d) i+eval p (P.b i)
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  dsimp only [v] at diff
  linear_combination -diff

theorem stationarySupport (m : ℕ) (size : 1≤m) : ∃ B : ℕ, ∀ (k : Type) [Field k] [NeZero (2:k)] (P : Pencil k m),
    ∃ S : Set (Vec (Alg k) ((m+2)+(m+2))),complexity S B ∧ codimAtLeast S (2*m) ∧
      ∀ (d v : Vec k m) (p l : Vec k 2),(P.matrix p).det≠0 → v=0 →
        (2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i))=0 →
        geomGrid S (Fin.append (Fin.append d p) (Fin.append v l)) := by
  obtain ⟨B,images⟩ := polynomialImages 4 ((m+2)+(m+2)) (m+4) (by omega) (by omega)
  refine ⟨B,?_⟩
  intro k _ _ P
  let inc := Fin.castAdd 3 (n:=2)
  let ix := Fin.natAdd 2 (m:=3)
  let M := pencilPolynomial P
  let b := M.adjugate *ᵥ P.b
  let x (i : Fin m) : Poly k 5 := MvPolynomial.C (-(2:k)⁻¹)*X (ix 2)*rename inc (b i)
  let out : Fin ((m+2)+(m+2)) → Poly k 5 := Fin.append (Fin.append x (fun i ↦ X (inc i)))
    (Fin.append (0:Vec (Poly k 5) m) (fun j : Fin 2 ↦ X (ix (j.castSucc))))
  let f : Poly k 5 := X (ix 2)*rename inc M.det-1
  have proper : f≠0 := by intro eq; have ev := congrArg (eval (0:Vec k 5)) eq; simp [f] at ev
  have determinantDegree : M.det.totalDegree≤m := (SixRegular.memberDeterminant_homogeneous P).totalDegree_le
  have adjDegree (i j : Fin m) : (M.adjugate i j).totalDegree≤m-1 := by
    cases m with
    | zero => exact i.elim0
    | succ r =>
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
      apply (totalDegree_mul _ _).trans
      have sign : ((-1 : Poly k 2) ^ (j.val+i.val)).totalDegree=0 := by
        simpa using totalDegree_C (σ:=Fin 2) ((-1:k)^(j.val+i.val))
      rw [sign,zero_add]
      simpa using totalDegree_det_le (M:=M.submatrix j.succAbove i.succAbove)
        (fun a c ↦ Pencil.entry_degree P (j.succAbove a) (i.succAbove c))
  have df : f.totalDegree≤m+4 := (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans ((Nat.add_le_add (totalDegree_X _).le ((totalDegree_rename_le ..).trans determinantDegree)).trans (by omega)))
    (by simp))
  have db (i) : (b i).totalDegree≤(m-1)+2 := by
    unfold b Matrix.mulVec dotProduct
    exact (totalDegree_finsetSum ..).trans (Finset.sup_le fun j _ ↦ (totalDegree_mul ..).trans
      (Nat.add_le_add (adjDegree i j) (P.bquad j).totalDegree_le))
  have outD (i) : (out i).totalDegree≤m+4 := by
    cases i using Fin.addCases (m:=m+2) (n:=m+2) with
    | left i =>
      cases i using Fin.addCases (m:=m) (n:=2) with
      | left j =>
        simp only [out,Fin.append_left]
        exact (totalDegree_mul ..).trans ((Nat.add_le_add (isHomogeneous_C_mul_X _ _).totalDegree_le
          ((totalDegree_rename_le ..).trans (db j))).trans (by omega))
      | right j => simp [out,-Fin.natAdd_eq_addNat]
    | right i =>
      cases i using Fin.addCases (m:=m) (n:=2) <;> simp [out,-Fin.natAdd_eq_addNat]
  obtain ⟨_,S,_,_,complex,dim,record⟩ := images k f out proper df outD
  refine ⟨S,complex,by simpa only [show (m+2)+(m+2)-4=2*m by omega] using dim,?_⟩
  rintro d _ p l unit rfl stationary
  let s := (P.matrix p).det⁻¹
  let a : Vec k 3 := Fin.snoc l s
  let y : Vec k 5 := Fin.append p a
  have heads : y ∘ inc=p := funext (Fin.append_left p a)
  have tail (i) : y (ix i)=a i := Fin.append_right ..
  have depth : y (ix 2)=s := (tail 2).trans (Fin.snoc_last ..)
  have cut : eval y f=0 := by simp [f,eval_rename,heads,depth,s,M,SixRegular.memberDeterminant_eval,unit]
  have read (i) : eval p (b i)=((P.matrix p).adjugate *ᵥ (fun j ↦ eval p (P.b j))) i := by
    change eval p ((M.adjugate *ᵥ P.b) i)=_
    rw [RingHom.map_mulVec,←RingHom.mapMatrix_apply,RingHom.map_adjugate]
    rw [show (eval p).mapMatrix M=P.matrix p from Pencil.eval_matrix P p]
    rfl
  let A := P.matrix p
  have stat := add_eq_zero_iff_eq_neg.mp stationary
  have adj : A.adjugate *ᵥ (fun i ↦ eval p (P.b i))= -(2:k) • (A.det • d) := by
    have h := congrArg (fun u : Vec k m ↦ A.adjugate *ᵥ u) (neg_eq_iff_eq_neg.mpr stat).symm
    change A.adjugate *ᵥ (fun i ↦ eval p (P.b i))=A.adjugate *ᵥ (-((2:k) • (A *ᵥ d))) at h
    rw [h,mulVec_neg,mulVec_smul,mulVec_mulVec,A.adjugate_mul,smul_mulVec,one_mulVec,neg_smul]
  have coord (i) : eval y (x i)=d i := by
    simp only [x,map_mul,eval_C,eval_X,depth,eval_rename,heads,read]
    change -(2:k)⁻¹*s*(A.adjugate *ᵥ _) i=_
    rw [adj]
    change -(2:k)⁻¹*(A.det)⁻¹*(-2*(A.det*d i))=d i
    have nA : A.det≠0 := unit
    field_simp [nA,NeZero.ne (2:k)]
  have hit := (record y).2 cut
  convert hit using 1
  funext i
  cases i using Fin.addCases (m:=m+2) (n:=m+2) with
  | left i =>
    cases i using Fin.addCases (m:=m) (n:=2) with
    | left j => simp only [out,Fin.append_left,coord]
    | right j => simp only [out,Fin.append_left,Fin.append_right,eval_X]; exact (congrFun heads j).symm
  | right i => cases i using Fin.addCases (m:=m) (n:=2) <;> simp [out,tail,a,-Fin.natAdd_eq_addNat]

end DimensionGrowth.Pencil.ZeroCentre
