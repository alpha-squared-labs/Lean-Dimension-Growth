/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentre

/-! The nonzero compatibility vector on a singular ray in the moving-pencil count in eight
effective variables. The direction is the first normal basis vector. At rank one the second binary
quadratic coordinate spans the radical of the member there. -/

@[expose] public noncomputable section
open Module MvPolynomial Finset Matrix
open scoped Classical
namespace DimensionGrowth.MovingEightSingularDirection
variable {k : Type} [Field k]

/-- Retain the transverse output, the common-radical output, and, at rank
one, the coefficient of the binary radical. The variables in each half of
the original joint space have order `(a₁,a₂,a₀,t₁,t₂,ξ,x₁,x₂)`. -/
def project (rad : Bool) (v : Vec k 8) : Vec k 3 := ![v 1,v 2,if rad then v 7 else 0]

def displacement (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h : Vec k 8) : Vec k 3 := project rad (fun i ↦ eval h (MovingEightZeroCentre.weights P b H i))

def ray (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) : Vec k 3 :=
  ![eval ![1,0] (b 1),eval ![1,0] H,if rad then eval ![1,0] (P.b 1) else 0]

def exceptional (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) : Set (Vec k 16) :=
  {z | let K := ray rad P b H
       (∃ u : k, project rad (back (m:=8) z) = u • K) ∧ (∃ v : k, displacement rad P b H (front (n:=8) z) = v • K)}

/-- Two distinct compatible scalars force both the original frequency
projection and the original displacement projection into the ray line. -/
theorem twoScalars {A D K : Vec k 3} {u v m t : k}
    (distinct : u ≠ v) (one : A+u • D+m • K=0) (two : A+v • D+t • K=0) :
    (∃ a : k, A=a • K) ∧ ∃ d : k, D=d • K := by
  have eq (i) := congrFun one i
  have eq' (i) := congrFun two i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq eq'
  let d := (t-m)/(u-v)
  have dd : D = d • K := by
    funext i
    change D i = (t-m)/(u-v)*K i
    field_simp [sub_ne_zero.mpr distinct]
    linear_combination eq i - eq' i
  refine ⟨⟨-u*d-m,?_⟩,d,dd⟩
  funext i
  have h := eq i
  rw [dd,Pi.smul_apply,smul_eq_mul] at h
  change A i = (-u*d-m)*K i
  linear_combination h

/-- At the singular member, a regular pencil cannot have the second
binary row zero in both coefficient matrices. -/
theorem transverseRow (P : Pencil k 2) (regular : P.regular) (rad : ∀ j, P.M₀ 1 j = 0) :
    ∃ i, P.M₁ 1 i ≠ 0 := by
  obtain ⟨t,nt⟩ := regular
  by_contra! all
  exact nt (by simp [Pencil.matrix,Matrix.det_fin_two,rad,all])

/-- For free `U` at rank one, two original frequency equations and one
proper displacement equation give joint codimension three in sixteen
coordinates. On the sample transverse normal displacement `(0,1)`, varying
`w` and `d` independently moves the first and third entries of `D`. -/
theorem exceptional_codim [Infinite k] [NeZero (2:k)] (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (regular : P.regular) (rad : ∀ j, P.M₀ 1 j=0) :
    codimAtLeast (exceptional true P b H) 3 := by
  let K := ray true P b H
  let W := MovingEightZeroCentre.weights P b H
  let test : Poly k 8 := if K 2=0 then W 7 else C (K 2)*W 1-C (K 0)*W 7
  let h (w d e : k) : Vec k 8 := ![0,0,0,0,1,w,d,e]
  have sample (w d e : k) : (fun i : Fin 2 ↦ h w d e ((![3,4] : Fin 2 → Fin 8) i)) = ![0,1] := by funext i; fin_cases i <;> rfl
  have read₀ (w d e) : eval (h w d e) (W 1) = w + eval ![0,1] (b 1) := by
    simp [W,MovingEightZeroCentre.weights,h,eval_rename,Function.comp_def]
    exact congrArg (fun a ↦ eval a (b 1)) (sample w d e)
  have read₂ (w d e) : eval (h w d e) (W 7) =
      2*(P.M₁ 1 0*d+P.M₁ 1 1*e)+eval ![0,1] (P.b 1) := by
    simp [W,MovingEightZeroCentre.weights,h,eval_rename,Function.comp_def,Fin.sum_univ_two]
    exact congrArg (fun a ↦ eval a (P.b 1)) (sample w d e)
  have nz : test ≠ 0 := by
    intro zero
    have bad (w d e) := congrArg (eval (h w d e)) zero
    by_cases last : K 2=0
    · simp only [test,ite_eq_left last,read₂,map_zero] at bad
      obtain ⟨i,ni⟩ := transverseRow P regular rad
      fin_cases i
      · change P.M₁ 1 0 ≠ 0 at ni
        exact (mul_ne_zero (NeZero.ne (2:k)) ni) (by linear_combination bad 0 1 0 - bad 0 0 0)
      · change P.M₁ 1 1 ≠ 0 at ni
        exact (mul_ne_zero (NeZero.ne (2:k)) ni) (by linear_combination bad 0 0 1 - bad 0 0 0)
    · simp only [test,ite_eq_right last,map_sub,map_mul,eval_C,read₀,read₂,map_zero] at bad
      exact last (by linear_combination bad 1 0 0 - bad 0 0 0)
  let fill {R : Type} [CommRing R] (z : Fin 3 → R) (a : Fin 6 → R) :=
    (![a 0,a 5*z 0,a 5*z 1,a 1,a 2,a 3,a 4,a 5*z 2] : Fin 8 → R)
  let freq : Fin 8 → Poly k 14 := fill (fun i ↦ C (K i)) (fun i ↦ X (i.natAdd 8))
  let out : Fin 16 → Poly k 14 := Fin.append (fun i ↦ X (i.castAdd 6)) freq
  let V := {h : Vec k 8 | eval h test = 0}
  have subset : exceptional true P b H ⊆ parametrizedImage (a:=6) V out := by
    intro z hz
    let x : Vec k 8 := front (n:=8) z
    let l : Vec k 8 := back (m:=8) z
    obtain ⟨⟨a,ha⟩,d,hd⟩ := hz
    have hit (i : Fin 3) : displacement true P b H x i = d*K i := congrFun hd i
    have va : x ∈ V := by
      have v₀ : eval x (W 1) = d*K 0 := hit 0
      have v₂ : eval x (W 7) = d*K 2 := hit 2
      change eval x test=0
      by_cases zero : K 2=0
      · simp [test,zero,v₂]
      · simp only [test,ite_eq_right zero,map_mul,map_sub,eval_C,v₀,v₂]; ring
    let u : Vec k 6 := ![l 0,l 3,l 4,l 5,l 6,a]
    refine ⟨x,va,u,?_⟩
    funext i
    cases i using Fin.addCases (m:=8) (n:=8) with
    | left i => simp [out,x,front]
    | right i =>
      change eval (Fin.append x u) (out (i.natAdd 8)) = l i
      rw [show out (i.natAdd 8) = freq i from Fin.append_right ..]
      have read (j : Fin 3) : project true l j = a*K j := congrFun ha j
      have e₀ : Fin.append x u 8 = l 0 := Fin.append_right x u (0 : Fin 6)
      have e₁ : Fin.append x u 9 = l 3 := Fin.append_right x u (1 : Fin 6)
      have e₂ : Fin.append x u 10 = l 4 := Fin.append_right x u (2 : Fin 6)
      have e₃ : Fin.append x u 11 = l 5 := Fin.append_right x u (3 : Fin 6)
      have e₄ : Fin.append x u 12 = l 6 := Fin.append_right x u (4 : Fin 6)
      have e₅ : Fin.append x u 13 = a := Fin.append_right x u (5 : Fin 6)
      fin_cases i <;> simp [freq,fill,e₀,e₁,e₂,e₃,e₄,e₅] <;>
        first | exact (read 0).symm | exact (read 1).symm | exact (read 2).symm
  have image := parametrizedImage_dimension (a:=6) V out
  have hypo := affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=7) nz)
  refine Or.inr ⟨by decide,(affineDim_mono subset).trans (image.trans ?_)⟩
  change affineDim V + 6 ≤ 13
  calc
    _ ≤ (7 : WithBot ℕ∞)+6 := add_le_add hypo le_rfl
    _ = 13 := by norm_num

end DimensionGrowth.MovingEightSingularDirection
