/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryCentre
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreEndpoint
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Polynomial parameters for the full singular binary incidence.
The variables are p, the normalized translated centre, the scalar sum
and ratio, and the original binary shift. Both frequencies are recovered. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

variable {k : Type} [Field k] (M : SixPolarBinaryModel k)

def joinedBase (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2) : Vec k ((3+5)+(2+2)) :=
  Fin.append (Fin.append p v) (Fin.append h w)

def recoverSingular (p t : Vec k 3) (σ ρ : k) (h : Vec k 2) : Vec k (12+5) :=
  let x := t-ρ • p
  let b := σ*(1-ρ)
  let r := σ*ρ
  let z := Fin.append x (![b,r]:Vec k 2)
  let v := -(b • M.ternary.mapValue x+r • M.ternary.mapValue (x+p))
  let w := -(M.binaryFrequency h 0 p z)
  Fin.append (joinedBase p v h w) z

/-- A point in the singular incidence is recovered polynomially from
its displacement, translated centre, two scalars and binary shift.
On the zero-centre piece the normalized centre is a common quadratic zero. -/
theorem singularDomain_parameters (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2)
    {z} (mem : z∈M.singularDomain p v h w) :
    ∃ (t : Vec k 3) (σ ρ : k), M.factor t=0 ∧
      M.recoverSingular p t σ ρ h=Fin.append (joinedBase p v h w) z ∧
      (z∈zeroCentreEndpointFiber M.ternary p v → M.ternary.mapValue t=0) := by
  let b := back z 0
  let r := back z 1
  let σ := b+r
  let ρ := r/σ
  let x := front (n:=2) z
  let t := x+ρ • p
  have ns : σ≠0 := right_ne_zero_of_mul mem.1.1
  have right : σ*ρ=r := by dsimp only [ρ];field_simp
  have left : σ*(1-ρ)=b := by rw [mul_sub,mul_one,right];dsimp only [σ];ring
  have cen : σ • t=σ • x+r • p := by rw [show t=x+ρ • p from rfl,smul_add,smul_smul,right]
  refine ⟨t,σ,ρ,?_,?_,?_⟩
  · apply (mul_eq_zero.mp (show σ*M.factor t=0 from ?_)).resolve_left ns
    have α := mem.2.1
    change b*M.factor x+r*M.factor (x+p)=0 at α
    rw [map_add] at α
    rw [←show M.factor (σ • t)=σ*M.factor t from M.factor.map_smul _ _,cen,map_add,map_smul,map_smul]
    change (b+r)*M.factor x+r*M.factor p=0
    linear_combination α
  · have xx : t-ρ • p=x := add_sub_cancel_right x _
    have zz : Fin.append x (![b,r]:Vec k 2)=z := by
      rw [show (![b,r]:Vec k 2)=back z from funext (fun i ↦ by fin_cases i <;> rfl)]
      exact Fin.append_castAdd_natAdd
    have ve : -(b • M.ternary.mapValue x+r • M.ternary.mapValue (x+p))=v := neg_eq_iff_eq_neg.mpr mem.1.2.2.2
    have we : -(M.binaryFrequency h 0 p z)=w := by
      have beta := mem.2.2
      change _+w=0 at beta
      unfold binaryFrequency;rw [add_zero]
      exact neg_eq_iff_eq_neg.mpr (add_eq_zero_iff_eq_neg.mp beta)
    dsimp only [recoverSingular]
    rw [xx,left,right,zz,ve,we]
  · intro hz
    have zero := zeroCentre_clearedValue M.ternary p v hz
    change M.ternary.mapValue (σ • x+r • p)=0 at zero
    rw [←cen] at zero
    funext i
    have one := congrFun zero i
    change eval (σ • t) (M.ternary.outputs i)=0 at one
    rw [(M.ternary.quadratic i).eval_smul] at one
    exact (mul_eq_zero.mp one).resolve_left (pow_ne_zero 2 ns)

/-- The parametrization has degree at most six, uniformly in all
ground-field quadratic coefficients and in the nonsingular matrix. -/
theorem singularParameter_polynomials :
    ∃ F : Fin (12+5) → Poly k (6+4), (∀ i,(F i).totalDegree≤6) ∧
      ∀ (p t : Vec k 3) (σ ρ : k) (h : Vec k 2),
        let u := Fin.append (Fin.append p t) (Fin.append (![σ,ρ]:Vec k 2) h)
        (fun i ↦ eval u (F i))=M.recoverSingular p t σ ρ h := by
  let P (i : Fin 3) : Poly k (6+4) := X ((i.castAdd 3).castAdd 4)
  let T (i : Fin 3) : Poly k (6+4) := X ((i.natAdd 3).castAdd 4)
  let s : Poly k (6+4) := X (((0:Fin 2).castAdd 2).natAdd 6)
  let a : Poly k (6+4) := X (((1:Fin 2).castAdd 2).natAdd 6)
  let J (i : Fin 2) : Poly k (6+4) := X ((i.natAdd 2).natAdd 6)
  let X₀ (i : Fin 3) := T i-a*P i
  let X₁ (i : Fin 3) := X₀ i+P i
  let B := s*(1-a)
  let R := s*a
  let V (i : Fin 5) := -(B*aeval X₀ (M.ternary.outputs i)+R*aeval X₁ (M.ternary.outputs i))
  let L := aeval X₁ (functionalPolynomial M.factor)
  let row (i : Fin 2) := aeval J (linForm (M.matrix i))
  let W (i : Fin 2) := -(B*aeval X₀ (M.mixed i)+R*(aeval X₁ (M.mixed i)+(C (2:k)*L)*row i))
  let F := Fin.append (Fin.append (Fin.append P V) (Fin.append J W)) (Fin.append X₀ (![B,R]:Vec _ 2))
  refine ⟨F,?_,?_⟩
  · have degree (i : Fin 3) : (X₀ i).totalDegree≤2 := by
      apply (totalDegree_sub ..).trans (max_le (by simp [T]) ((totalDegree_mul ..).trans (by simp [a,P])))
    have shift (i : Fin 3) : (X₁ i).totalDegree≤2 :=
      (totalDegree_add ..).trans (max_le (degree i) (by simp [P]))
    have compose {U : Fin 3 → Poly k (6+4)} (u : ∀ i,(U i).totalDegree≤2) {Q : Poly k 3} (q : Q.IsHomogeneous 2) :
        (aeval U Q).totalDegree≤4 := (totalDegree_aeval_le (D:=2) Q (fun i _ ↦ u i)).trans (Nat.mul_le_mul_right 2 q.totalDegree_le)
    have db : B.totalDegree≤2 := (totalDegree_mul s (1-a)).trans (Nat.add_le_add
      (by simp [s] : s.totalDegree≤1) ((totalDegree_sub (1:Poly k (6+4)) a).trans (by simp [a] : _≤1)))
    have dr : R.totalDegree≤2 := (totalDegree_mul ..).trans (by simp [s,a])
    have dl : L.totalDegree≤2 := (totalDegree_aeval_le (D:=2) (functionalPolynomial M.factor) (fun i _ ↦ shift i)).trans
      (Nat.mul_le_mul_right 2 (functionalPolynomial_hom M.factor).totalDegree_le)
    have linear (i : Fin 2) : (linForm (M.matrix i)).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ (fun j _ ↦ (isHomogeneous_X k j).C_mul _)
    have drow (i : Fin 2) : (row i).totalDegree≤1 :=
      (totalDegree_aeval_le (D:=1) (linForm (M.matrix i)) (fun j _ ↦ by simp [J])).trans (by simpa using (linear i).totalDegree_le)
    have dv (i : Fin 5) : (V i).totalDegree≤6 := by
      dsimp only [V];rw [totalDegree_neg]
      exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add db (compose degree (M.ternary.quadratic i))))
        ((totalDegree_mul ..).trans (Nat.add_le_add dr (compose shift (M.ternary.quadratic i)))))
    have dw (i : Fin 2) : (W i).totalDegree≤6 := by
      have lin : (C (2:k)*L).totalDegree≤2 := (totalDegree_mul ..).trans (by simpa using dl)
      have mix : ((C (2:k)*L)*row i).totalDegree≤4 := ((totalDegree_mul ..).trans (Nat.add_le_add lin (drow i))).trans (by decide)
      dsimp only [W];rw [totalDegree_neg]
      exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add db (compose degree (M.homogeneous i))))
        ((totalDegree_mul ..).trans (Nat.add_le_add dr ((totalDegree_add ..).trans (max_le (compose shift (M.homogeneous i)) mix)))))
    intro i
    cases i using Fin.addCases with
    | left i =>
      change Fin ((3+5)+(2+2)) at i
      cases i using Fin.addCases with
      | left i => cases i using Fin.addCases with
        | left i => simp [F,P,-Fin.natAdd_eq_addNat]
        | right i => simpa only [F,Fin.append_left,Fin.append_right] using dv i
      | right i => cases i using Fin.addCases with
        | left i => simp [F,J,-Fin.natAdd_eq_addNat]
        | right i => simpa only [F,Fin.append_left,Fin.append_right] using dw i
    | right i =>
      change Fin (3+2) at i
      cases i using Fin.addCases with
      | left i => simpa only [F,Fin.append_left,Fin.append_right] using (degree i).trans (by decide : 2≤6)
      | right i =>
        simp only [F,Fin.append_right]
        fin_cases i
        · exact db.trans (by decide)
        · exact dr.trans (by decide)
  intro p t σ ρ h u
  let x := t-ρ • p
  let b := σ*(1-ρ)
  let r := σ*ρ
  let z := Fin.append x (![b,r]:Vec k 2)
  have ep (i) : eval u (P i)=p i := by simp [P,u,-Fin.natAdd_eq_addNat]
  have et (i) : eval u (T i)=t i := by simp [T,u,-Fin.natAdd_eq_addNat]
  have eh (i) : eval u (J i)=h i := by simp [J,u,-Fin.natAdd_eq_addNat]
  have es : eval u s=σ := by simp only [s,eval_X,u,Fin.append_right,Fin.append_left,Matrix.cons_val_zero]
  have ea : eval u a=ρ := by simp only [a,eval_X,u,Fin.append_right,Fin.append_left,Matrix.cons_val_one,Matrix.cons_val_zero]
  have ex (i) : eval u (X₀ i)=x i := by simp [X₀,map_sub,et,ea,ep,x]
  have ex' (i) : eval u (X₁ i)=(x+p) i := by simp [X₁,ex,ep]
  have eb : eval u B=b := by simp [B,b,es,ea]
  have er : eval u R=r := by simp [R,r,es,ea]
  have sub {n : ℕ} (Y : Fin n → Poly k (6+4)) (y : Vec k n) (vals : ∀ i,eval u (Y i)=y i) (Q : Poly k n) :
      eval u (aeval Y Q)=eval y Q := by
    change aeval (R:=k) u (aeval Y Q)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    apply congrArg (fun v : Vec k n ↦ eval v Q)
    exact funext vals
  have ev (i) : eval u (V i)= -(b*M.ternary.mapValue x i+r*M.ternary.mapValue (x+p) i) := by
    simp only [V,map_neg,map_add,map_mul,eb,er,sub _ _ ex,sub _ _ ex'];rfl
  have el : eval u L=M.factor (x+p) := (sub _ _ ex' _).trans (eval_functionalPolynomial ..)
  have ej (i) : eval u (row i)=(M.matrix *ᵥ h) i := (sub _ _ eh _).trans (by simp [linForm,mulVec,dotProduct])
  have ew (i) : eval u (W i)= -(b*M.linearTerm x i+r*(M.linearTerm (x+p) i+2*M.factor (x+p)*(M.matrix *ᵥ h) i)) := by
    simp only [W,map_neg,map_add,map_mul,eval_C,eb,er,sub _ _ ex,sub _ _ ex',el,ej];rfl
  have head : front z=x := funext (Fin.append_left x _)
  have ends : back z=(![b,r]:Vec k 2) := funext (Fin.append_right x _)
  have we (i) : eval u (W i)= -(M.binaryFrequency h 0 p z i) := by
    rw [ew]
    simp [binaryFrequency,head,ends,-Fin.natAdd_eq_addNat];ring
  funext i
  cases i using Fin.addCases with
  | left i =>
    change Fin ((3+5)+(2+2)) at i
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases with
      | left i => exact (show eval u (F _) =eval u (P i) by simp [F,-Fin.natAdd_eq_addNat]).trans (by simpa [recoverSingular,joinedBase,-Fin.natAdd_eq_addNat] using ep i)
      | right i => simpa only [F,recoverSingular,joinedBase,Fin.append_left,Fin.append_right,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using ev i
    | right i => cases i using Fin.addCases with
      | left i => simpa only [F,recoverSingular,joinedBase,Fin.append_left,Fin.append_right] using eh i
      | right i => simpa only [F,recoverSingular,joinedBase,Fin.append_left,Fin.append_right,Pi.neg_apply] using we i
  | right i =>
    change Fin (3+2) at i
    cases i using Fin.addCases with
    | left i => simpa only [F,recoverSingular,Fin.append_left,Fin.append_right] using ex i
    | right i =>
      simp only [F,recoverSingular,Fin.append_right]
      fin_cases i
      · exact eb
      · exact er

end DimensionGrowth.SixPolarBinaryModel
