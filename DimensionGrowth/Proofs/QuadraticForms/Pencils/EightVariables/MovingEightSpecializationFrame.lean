/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrameTests
public import DimensionGrowth.Models
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! Coefficient-ring frames for the geometric moving pencil. The symmetric
binary members have three independent entries each. The five binary
quadrics include both moving outputs, the base form and the two twists. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.MovingEightSpecialization
variable {R S k : Type} [CommRing R] [CommRing S] [Field k] {n : ℕ}

structure Frame (R : Type) [CommRing R] (n : ℕ) where
  A : Matrix (Fin 8) (Fin n) R
  entries : Fin 2 → Fin 3 → R
  forms : Fin 5 → Poly R 2
  tail : Poly R 2

def Frame.change (U : Frame R n) (φ : R →+* S) : Frame S n :=
  ⟨U.A.map φ,fun i j ↦ φ (U.entries i j),fun i ↦ MvPolynomial.map φ (U.forms i),MvPolynomial.map φ U.tail⟩

def Frame.member (U : Frame R n) (i : Fin 2) : Mat R 2 :=
  !![U.entries i 0,U.entries i 1;U.entries i 1,U.entries i 2]

theorem Frame.member_map (U : Frame R n) (φ : R →+* S) (i : Fin 2) : (U.change φ).member i=(U.member i).map φ := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

def Frame.b (U : Frame R n) (i : Fin 2) := U.forms ((![0,1] : Fin 2 → Fin 5) i)

def Frame.pencil (U : Frame k n) (quadratic : ∀ i,(U.forms i).IsHomogeneous 2) (cube : U.tail.IsHomogeneous 3) : Pencil k 2 where
  M₀ := U.member 0
  M₁ := U.member 1
  sym₀ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  sym₁ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  b i := U.forms ((![3,4] : Fin 2 → Fin 5) i)
  bquad i := quadratic _
  C := U.tail
  cubic := cube

def binary (Q : Poly R 2) : Poly R 8 := rename (![3,4] : Fin 2 → Fin 8) Q

def Frame.equation (U : Frame R n) : Poly R 8 :=
  let m i j : Poly R 8 := X 3*C (U.member 0 i j)+X 4*C (U.member 1 i j)
  X 0*(X 3*X 5+binary (U.forms 0))+X 1*(X 4*X 5+binary (U.forms 1))+X 2*binary (U.forms 2)+
    (X 6*(m 0 0*X 6+m 0 1*X 7)+X 7*(m 1 0*X 6+m 1 1*X 7))+
    (binary (U.forms 3)*X 6+binary (U.forms 4)*X 7)+binary U.tail

def Frame.original (U : Frame R n) : Poly R n := aeval (normalFrameEntry U.A) U.equation

theorem Frame.original_map (U : Frame R n) (φ : R →+* S) : MvPolynomial.map φ U.original=(U.change φ).original := by
  have eq : MvPolynomial.map φ U.equation=(U.change φ).equation := by
    simp [Frame.equation,binary,map_rename,Frame.change,Frame.member]
  have entries (i) : map φ (normalFrameEntry U.A i)=normalFrameEntry (U.change φ).A i := by simp [normalFrameEntry,Frame.change]
  simp only [Frame.original,map_aeval_eq_aeval_map_map,eq,entries]

theorem Frame.original_eval (U : Frame k n) (x : Vec k n) : eval x U.original=eval (U.A *ᵥ x) U.equation := by
  change aeval (R:=k) x (aeval _ _)=_
  rw [comp_aeval_apply]
  have pt (i) : eval x (normalFrameEntry U.A i)=(U.A *ᵥ x) i := by simp [normalFrameEntry,mulVec,dotProduct]
  exact congrArg (fun v ↦ eval v U.equation) (funext pt)

abbrev Source (k : Type) := (Vec k 2 × Vec k 2) × ((Vec k 2 × k) × k)

def coords : Vec k 8 ≃ₗ[k] Source k where
  toFun z := ((![z 3,z 4],![z 6,z 7]),((![z 0,z 1],z 5),z 2))
  invFun u := ![u.2.1.1 0,u.2.1.1 1,u.2.2,u.1.1 0,u.1.1 1,u.2.1.2,u.1.2 0,u.1.2 1]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv u := by ext i <;> first | fin_cases i <;> rfl | rfl
  map_add' u v := by ext i <;> first | fin_cases i <;> rfl | rfl
  map_smul' c v := by ext i <;> first | fin_cases i <;> rfl | rfl

theorem Frame.equation_eval (U : Frame k n) (quadratic : ∀ i,(U.forms i).IsHomogeneous 2) (cube : U.tail.IsHomogeneous 3)
    (z : Vec k 8) : let P := U.pencil quadratic cube
    let u := coords z
    eval z U.equation=dot u.2.1.1 (fun i ↦ u.1.1 i*u.2.1.2+eval u.1.1 (U.b i))+u.2.2*eval u.1.1 (U.forms 2)+
      quad (P.matrix u.1.1) u.1.2 + dot (fun i ↦ eval u.1.1 (P.b i)) u.1.2+eval u.1.1 P.C := by
  have pt : z ∘ (![3,4] : Fin 2 → Fin 8)=![z 3,z 4] := by funext i; fin_cases i <;> rfl
  simp [coords,Frame.equation,Frame.b,Frame.pencil,binary,eval_rename,pt,quad,dot,Pencil.matrix,mulVec,dotProduct,Fin.sum_univ_two]

/-- Full rank of the surjective coordinate map, plus a polynomial identity
and the two pencil conditions, reconstruct the original moving model. -/
theorem Frame.moving (U : Frame k n) (quadratic : ∀ i,(U.forms i).IsHomogeneous 2) (cube : U.tail.IsHomogeneous 3)
    (base : U.forms 2≠0) (sur : Function.Surjective U.A.mulVec) (reg : (U.pencil quadratic cube).regular)
    (nonzero : ∀ t,t≠0 → (U.pencil quadratic cube).matrix t≠0) : movingEight U.original := by
  exact ⟨U.pencil quadratic cube,U.b,U.forms 2,fun _ ↦ quadratic _,quadratic _,base,reg,nonzero,
    coords.toLinearMap.comp U.A.mulVecLin,coords.surjective.comp sur,fun x ↦ (U.original_eval x).trans (U.equation_eval quadratic cube _)⟩

def Frame.matrixAt (U : Frame R n) (t : Vec R 2) : Mat R 2 := t 0 • U.member 0+t 1 • U.member 1

def Frame.valid (U : Frame k n) : Prop := (∀ i,(U.forms i).IsHomogeneous 2) ∧ U.tail.IsHomogeneous 3 ∧
  U.forms 2≠0 ∧ Function.Surjective U.A.mulVec ∧ (∃ t,(U.matrixAt t).det≠0) ∧ (∀ t,t≠0 → U.matrixAt t≠0)

theorem moving_iff [Infinite k] (F : Poly k n) : movingEight F ↔ ∃ U : Frame k n,U.valid ∧ U.original=F := by
  constructor
  · rintro ⟨P,b,H,hb,hH,nH,reg,no,R,onto,form⟩
    let L := coords.symm.toLinearMap.comp R
    let entries (M : Mat k 2) := (![M 0 0,M 0 1,M 1 1] : Vec k 3)
    let U : Frame k n := ⟨L.toMatrix',![entries P.M₀,entries P.M₁],![b 0,b 1,H,P.b 0,P.b 1],P.C⟩
    have hq (i) : (U.forms i).IsHomogeneous 2 := by fin_cases i <;> first | exact hb _ | exact hH | exact P.bquad _
    have hc : U.tail.IsHomogeneous 3 := P.cubic
    have member₀ : U.member 0=P.M₀ := by ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact P.sym₀.apply _ _
    have member₁ : U.member 1=P.M₁ := by ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact P.sym₁.apply _ _
    have twist : (U.pencil hq hc).b=P.b := by funext i; fin_cases i <;> rfl
    have eqb : U.b=b := by funext i; fin_cases i <;> rfl
    have val (x) : U.A *ᵥ x=L x := L.toMatrix'_mulVec x
    have sur : Function.Surjective U.A.mulVec := fun u ↦ by
      obtain ⟨v,hv⟩ := (coords.symm.surjective.comp onto) u
      exact ⟨v,(val v).trans hv⟩
    have mat (t) : U.matrixAt t=P.matrix t := by simp [Frame.matrixAt,Pencil.matrix,member₀,member₁]
    refine ⟨U,⟨hq,hc,nH,sur,?_,?_⟩,?_⟩
    · obtain ⟨t,d⟩ := reg; exact ⟨t,mat t ▸ d⟩
    · exact fun t nt ↦ mat t ▸ no t nt
    · apply MvPolynomial.funext
      intro x
      have point : coords (L x)=R x := coords.apply_symm_apply _
      have pencilMat (t) : (U.pencil hq hc).matrix t=P.matrix t := mat t
      rw [U.original_eval,U.equation_eval hq hc,pencilMat,twist,eqb,val,point,form]
      rfl

  · rintro ⟨U,⟨hq,hc,nH,sur,reg,all⟩,rfl⟩
    exact U.moving hq hc nH sur reg all

end DimensionGrowth.MovingEightSpecialization
