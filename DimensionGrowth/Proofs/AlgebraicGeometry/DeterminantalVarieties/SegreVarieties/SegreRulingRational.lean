/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisParameters
import Mathlib.Algebra.MvPolynomial.Funext

/-! Dominance of a rational parametrization of a top component on a
principal affine open. A single common denominator suffices for the
three original coordinates of the critical Segre ruling. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n e : ℕ}

private theorem clearedRationalPolynomial (Q : Fin n → Poly k e) (g : Poly k e) (f : Poly k n) :
    ∃ (d : ℕ) (P : Poly k e),∀ x,eval x g≠0 →
      eval (fun i ↦ eval x (Q i)/eval x g) f=eval x P/(eval x g)^d := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,MvPolynomial.C c,fun x _ ↦ by simp⟩
  | add f h hf hh =>
    obtain ⟨d,P,p⟩ := hf
    obtain ⟨l,J,j⟩ := hh
    refine ⟨d+l,P*g^l+J*g^d,fun x nx ↦ ?_⟩
    simp only [map_add,p x nx,j x nx,map_mul,map_pow,pow_add]
    field_simp [nx]
  | mul_X f i hf =>
    obtain ⟨d,P,p⟩ := hf
    refine ⟨d+1,P*Q i,fun x nx ↦ ?_⟩
    rw [map_mul,eval_X,p x nx,map_mul,pow_succ,div_mul_div_comm]

/-- Every defined value of the rational parametrization is on each
top component of the expected dimension, including values outside the
original bounded open under consideration. -/
theorem rationalParameters_mem_topComponent [Infinite k] (Q : Fin n → Poly k e) (g : Poly k e) (ng : g≠0)
    (S C : Set (Vec k n)) (cover : S⊆(fun x i ↦ eval x (Q i)/eval x g) '' {x | eval x g≠0})
    (top : topComponent S C e) (x : Vec k e) (nx : eval x g≠0) :
    (fun i ↦ eval x (Q i)/eval x g)∈C := by
  let U := {a : Vec k e | eval a g≠0}
  let R (a : Vec k e) (i : Fin n) := eval a (Q i)/eval a g
  let T := R '' U
  have prime : (vanishingIdeal k T).IsPrime := by
    refine ⟨?_,fun {f h} prod ↦ ?_⟩
    · intro full
      have one : (1:Poly k n)∈vanishingIdeal k T := full ▸ trivial
      exact one_ne_zero ((map_one _).symm.trans (one (R x) (Set.mem_image_of_mem _ nx)))
    · obtain ⟨d,P,p⟩ := clearedRationalPolynomial Q g f
      obtain ⟨l,J,j⟩ := clearedRationalPolynomial Q g h
      have eq : P*J*g=0 := by
        apply MvPolynomial.funext
        intro a
        simp only [map_mul,map_zero]
        by_cases nz : eval a g=0
        · rw [nz,mul_zero]
        · have van := prod (R a) (Set.mem_image_of_mem _ nz)
          change eval (R a) (f*h)=0 at van
          rw [map_mul,show eval (R a) f=_ from p a nz,show eval (R a) h=_ from j a nz,div_mul_div_comm] at van
          rw [(div_eq_zero_iff.mp van).resolve_right (mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ nz)),zero_mul]
      rcases mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right ng) with zero|zero
      · left
        rintro _ ⟨a,ha,rfl⟩
        change eval (fun i ↦ eval a (Q i)/eval a g) f=0
        simpa only [zero,map_zero,zero_div] using p a ha
      · right
        rintro _ ⟨a,ha,rfl⟩
        change eval (fun i ↦ eval a (Q i)/eval a g) h=0
        simpa only [zero,map_zero,zero_div] using j a ha
  let D : Poly k (e+1) := X (Fin.last e)*rename (Fin.castAdd 1) g-1
  let Z := {a : Vec k (e+1) | eval a D=0}
  let F (i : Fin n) : Poly k ((e+1)+0) := X (Fin.last e)*rename (Fin.castAdd 1) (Q i)
  have nd : D≠0 := by
    intro hd
    have v := congrArg (eval (0 : Vec k (e+1))) hd
    simp [D] at v
  have embed : T⊆parametrizedImage (a:=0) Z F := by
    rintro _ ⟨a,ha,rfl⟩
    let b : Vec k 1 := fun _ ↦ (eval a g)⁻¹
    let z := Fin.append a b
    have last : z (Fin.last e)=(eval a g)⁻¹ := Fin.append_right a b 0
    have head : z ∘ Fin.castAdd 1=a := funext (Fin.append_left a b)
    refine ⟨z,?_,Fin.elim0,funext fun i ↦ ?_⟩
    · change eval z D=0
      simp [D,last,eval_rename,head,show eval a g≠0 from ha]
    · rw [Fin.append_elim0]
      change eval z (X (Fin.last e)*rename (Fin.castAdd 1) (Q i))=R a i
      rw [map_mul,eval_X,last,eval_rename,head]
      exact (mul_comm ..).trans (div_eq_mul_inv ..).symm
  have cap : affineDim T≤e := (affineDim_mono embed).trans ((parametrizedImage_dimension Z F).trans
    (by simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost (d:=e) (hypersurface_dimAtMost nd)))
  exact irreducibleParameters_subset_topComponent T S C prime cap cover top (Set.mem_image_of_mem _ nx)

end DimensionGrowth
