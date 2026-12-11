/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPrincipalPhase
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomialValues
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomials
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomialValues
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! On a moving principal block, substitute the translated tangent
frequency into the completed regular-block phase. The normal frequencies
remain the two original variables after the gradient shift in the phase. -/
public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] {N r : ℕ}
local notation "p" => normalBaseArity N
local notation "J" => normalBaseArity N+4

private def toPrincipal (I : Fin r ↪ Fin N) (F : Poly k (N+2)) : Fin (normalBaseArity r+4) → Poly k J :=
  Fin.append (Fin.append (fun j : Fin 2 ↦ X ((aIx N j).castAdd 4))
    (Fin.append (fun _ : Fin (r+2) ↦ 0) (fun j : Fin r ↦ X (vIx N (I j))+u k N*grad F ((I j).castAdd 2))))
    (fun j : Fin 4 ↦ X (j.natAdd p))

def principalNormalPhase (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)) : Poly k J :=
  aeval (toPrincipal I F) (normalPlanePolynomial 0 (principalPencil P I)) +
    u k N*∑ i : Fin 2,grad F (i.natAdd N)*X (tIx N i)

def principalNormalMask (E : Poly k 2) : Poly k (normalBaseArity N+4) :=
  let t (i : Fin 2) : Poly k J := X (tIx N i)
  let h (i : Fin 2) : Poly k J := X (hIx N (i.natAdd N))
  rename (tIx N) E * aeval (fun i ↦ t i-rho k N*h i) E * aeval (fun i ↦ t i+(1-rho k N)*h i) E

theorem principalNormalDegrees (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)) (E : Poly k 2)
    {d : ℕ} (df : F.totalDegree≤3) (de : E.totalDegree≤d) :
    let B := 7*(6*r+30)+7*d+8
    (normalScalar k N).totalDegree≤B ∧ (pencilPolynomial (principalPencil P I)).det.totalDegree≤B ∧
      (principalNormalMask (N:=N) E).totalDegree≤B ∧ (principalNormalPhase P I F).totalDegree≤B := by
  intro B
  have ds : (normalScalar k N).totalDegree≤1 := (totalDegree_add ..).trans (by simp)
  have dr : (rho k N).totalDegree≤2 := (totalDegree_mul ..).trans (by simp)
  have do' : (1-rho k N).totalDegree≤2 := (totalDegree_sub ..).trans (max_le (by simp) dr)
  have du : (u k N).totalDegree≤5 := (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le ..).trans ds) dr)) do')
  have dg (i) : (grad F i).totalDegree≤2 := (totalDegree_rename_le ..).trans ((totalDegree_pderiv_le ..).trans (by omega))
  have sub (i) : (toPrincipal I F i).totalDegree≤7 := by
    cases i using Fin.addCases with
    | right i => simp [toPrincipal,-Fin.natAdd_eq_addNat]
    | left i =>
      cases i using Fin.addCases with
      | left i => simp [toPrincipal,-Fin.natAdd_eq_addNat]
      | right i =>
        cases i using Fin.addCases with
        | left i => simp [toPrincipal,-Fin.natAdd_eq_addNat]
        | right i =>
          simp only [toPrincipal,Fin.append_left,Fin.append_right]
          exact (totalDegree_add ..).trans (max_le ((totalDegree_X _).le.trans (by decide))
            ((totalDegree_mul ..).trans (Nat.add_le_add du (dg _))))
  have pr := normalPlanePolynomial_degrees (principalPencil P I) (F:=0) (by simp)
  refine ⟨ds.trans (by dsimp [B];omega),pr.2.1.trans (by dsimp [B];omega),?_,?_⟩
  · have part (s : Poly k J) (hs : s.totalDegree≤2) (i : Fin 2) :
        (s*X (hIx N (i.natAdd N))).totalDegree≤3 := (totalDegree_mul ..).trans (Nat.add_le_add hs (totalDegree_X _).le)
    unfold principalNormalMask
    apply (totalDegree_mul ..).trans
    have a := totalDegree_aeval_le (D:=3) E (fun i _ ↦ (totalDegree_sub (X (tIx N i)) _).trans
      (max_le ((totalDegree_X _).le.trans (by decide)) (part _ dr i)))
    have b := totalDegree_aeval_le (D:=3) E (fun i _ ↦ (totalDegree_add (X (tIx N i)) _).trans
      (max_le ((totalDegree_X _).le.trans (by decide)) (part _ do' i)))
    exact (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add ((totalDegree_rename_le ..).trans de) a)) b).trans (by dsimp [B];omega)
  · unfold principalNormalPhase
    apply (totalDegree_add ..).trans (max_le _ _)
    · exact (totalDegree_aeval_le (D:=7) _ (fun i _ ↦ sub i)).trans (by dsimp [B];omega)
    · have dg' : (∑ i : Fin 2,grad F (i.natAdd N)*X (tIx N i)).totalDegree≤3 :=
        totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (Nat.add_le_add (dg _) (totalDegree_X _).le)
      exact (totalDegree_mul ..).trans ((Nat.add_le_add du dg').trans (by dsimp [B];omega))

theorem principalNormalValues (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)) (E : Poly k 2)
    (a : Vec k 2) (h : Vec k (N+2)) (v : Vec k N) (t : Vec k 2) :
    let σ := a 0+a 1
    let ρ := a 1/σ
    let U := σ*ρ*(1-ρ)
    let Q := principalPencil P I
    let ν := v+U • front (n:=2) (gradientAt F h)
    let p₀ := back (m:=N) (n:=2) h
    let x := Fin.append t ![σ⁻¹,(Q.matrix t).det⁻¹]
    let y := Fin.append (normalParameter a h v) x
    (eval y (principalNormalMask (N:=N) E)≠0 ↔ eval t E≠0 ∧ eval (t-ρ • p₀) E≠0 ∧ eval (t+(1-ρ) • p₀) E≠0) ∧
    eval y (principalNormalPhase P I F)=σ*pencilPhase Q (σ⁻¹ • (ν ∘ I)) 0 t+dot (U • back (m:=N) (gradientAt F h)) t := by
  intro σ ρ U Q ν p₀ x y
  have aEq (i) : y ((aIx N i).castAdd 4)=a i := by simp [y,normalParameter,aIx,-Fin.natAdd_eq_addNat]
  have tEq (i) : y (tIx N i)=t i := by simp [y,x,tIx,-Fin.natAdd_eq_addNat]
  have hEq (i) : y (hIx N i)=h i := by simp [y,normalParameter,hIx,-Fin.natAdd_eq_addNat]
  have vEq (i) : y (vIx N i)=v i := by simp [y,normalParameter,vIx,-Fin.natAdd_eq_addNat]
  have gEq (i) : eval y (grad F i)=gradientAt F h i := by simp [grad,eval_rename,Function.comp_def,hEq,gradientAt]
  have rEq : eval y (rho k N)=ρ := by
    simp [rho,y,x,normalParameter,aIx,ρ,div_eq_mul_inv,-Fin.natAdd_eq_addNat]
    exact Or.inl rfl
  have uEq : eval y (u k N)=U := by
    dsimp only [u,U];rw [map_mul,map_mul,map_sub,map_one,rEq]
    have eq : eval y (sigma k N)=σ := by simp [y,sigma,eval_rename,Function.comp_def,normalScalar_eval,σ,-Fin.natAdd_eq_addNat]
    rw [eq]
  have subs : (fun i ↦ eval y (toPrincipal I F i))=Fin.append (normalParameter a (0 : Vec k (r+2)) (ν ∘ I)) x := by
    funext i;cases i using Fin.addCases with
    | right i => simp [toPrincipal,y,-Fin.natAdd_eq_addNat]
    | left i =>
      cases i using Fin.addCases with
      | left i => simp [toPrincipal,normalParameter,aEq,-Fin.natAdd_eq_addNat]
      | right i =>
        cases i using Fin.addCases with
        | left i => simp [toPrincipal,normalParameter,-Fin.natAdd_eq_addNat]
        | right i => simp [toPrincipal,normalParameter,ν,vEq,gEq,uEq,front,-Fin.natAdd_eq_addNat]
  constructor
  · simp only [principalNormalMask,map_mul,mul_ne_zero_iff,eval_rename,Function.comp_def,tEq,
      eval_substitute,map_sub,map_add,map_mul,map_one,rEq,eval_X,hEq,and_assoc]
    rfl
  have lifted := normalPlanePolynomial_eval Q (0:Poly k (r+2)) a (0:Vec k (r+2)) (ν ∘ I) t
  have zg : gradientAt (0:Poly k (r+2)) (0:Vec k (r+2))=0 := by ext i;simp [gradientAt]
  have fz : front (n:=2) (0:Vec k (r+2))=0 := rfl
  have bz : back (m:=r) (0:Vec k (r+2))=0 := rfl
  simp only [zg,fz,bz,smul_zero,add_zero,show dot (0:Vec k 2) t=0 from zero_dotProduct t] at lifted
  simp only [principalNormalPhase,map_add,eval_substitute,subs,map_mul,map_sum,gEq,eval_X,tEq,uEq]
  change _+U*((back (m:=N) (gradientAt F h)) ⬝ᵥ t)=_
  rw [show dot (U • back (m:=N) (gradientAt F h)) t=U*((back (m:=N) (gradientAt F h)) ⬝ᵥ t) from smul_dotProduct ..]
  exact congrArg (·+_) lifted

end DimensionGrowth.MovingRadical
