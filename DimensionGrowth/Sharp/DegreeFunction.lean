/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicLine
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d e r : ℕ} {f g : Vec k n → k}

def Deg (d : ℕ) (f : Vec k n → k) :=
  ∃ P : Poly k n, P.totalDegree ≤ d ∧ ∀ x, eval x P = f x

namespace Deg

theorem up (h : Deg d f) (le : d ≤ e) : Deg e f := by
  obtain ⟨p,dp,hp⟩ := h
  exact ⟨p,dp.trans le,hp⟩

theorem const (a : k) : Deg d (fun _ : Vec k n ↦ a) := ⟨C a,by simp,fun _ ↦ eval_C ..⟩

theorem coord (i : Fin n) : Deg 1 (fun z : Vec k n ↦ z i) := ⟨X i,by simp,fun _ ↦ eval_X ..⟩

theorem add (h : Deg d f) (q : Deg d g) : Deg d (fun z ↦ f z + g z) := by
  obtain ⟨P,a,A⟩ := h
  obtain ⟨Q,b,B⟩ := q
  exact ⟨P+Q,(totalDegree_add ..).trans (max_le a b),fun z ↦ by rw [map_add,A,B]⟩

theorem sub (h : Deg d f) (q : Deg d g) : Deg d (fun z ↦ f z - g z) := by
  obtain ⟨P,a,A⟩ := h
  obtain ⟨Q,b,B⟩ := q
  exact ⟨P-Q,(totalDegree_sub ..).trans (max_le a b),fun z ↦ by rw [map_sub,A,B]⟩

theorem mul (h : Deg d f) (q : Deg e g) : Deg (d+e) (fun z ↦ f z * g z) := by
  obtain ⟨P,a,A⟩ := h
  obtain ⟨Q,b,B⟩ := q
  exact ⟨P*Q,(totalDegree_mul ..).trans (Nat.add_le_add a b),fun z ↦ by rw [map_mul,A,B]⟩

theorem left (h : Deg d f) (a : k) : Deg d (fun z ↦ a * f z) :=
  ((const (d:=0) a).mul h).up (by omega)

theorem right (h : Deg d f) (a : k) : Deg d (fun z ↦ f z * a) :=
  h.mul (const (d:=0) a)

theorem pow (h : Deg d f) (t : ℕ) : Deg (d*t) (fun z ↦ f z ^ t) := by
  induction t with
  | zero => simp only [pow_zero];exact const _
  | succ t ih => simp only [pow_succ,Nat.mul_succ];exact ih.mul h

theorem sum {ι : Type} (s : Finset ι) {p : Vec k n → ι → k}
    (h : ∀ i ∈ s, Deg d (fun z ↦ p z i)) : Deg d (fun z ↦ ∑ i ∈ s, p z i) := by
  induction s using Finset.induction_on with
  | empty => simpa using const (n:=n) (d:=d) (0:k)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi ↦ h i (by simp [hi]))

theorem test {p : Vec k n → Vec k m} {P : Poly k m} (b : P.totalDegree ≤ e)
    (h : ∀ i, Deg d (fun x ↦ p x i)) : Deg (e*d) (fun z ↦ eval (p z) P) := by
  choose L de val using h
  refine ⟨pull L P,?_,?_⟩
  · have a := totalDegree_eval₂_C_comp_le (D:=d) P (RingHom.id k) (fun i _ ↦ de i)
    exact a.trans (Nat.mul_le_mul_right _ b)
  intro z
  rw [evPull,show (fun i ↦ eval z (L i)) = p z from funext fun i ↦ val i z]

end Deg

theorem fromSamples {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ι : Type} (s : ι → Dual k V) (sep : ∀ v, (∀ i, s i v = 0) → v = 0)
    (p : Vec k n → V) (h : ∀ i, Deg d (fun z ↦ s i (p z))) (l : Dual k V) :
    Deg d (fun z ↦ l (p z)) := by
  let S : Submodule k (Dual k V) := {
    carrier := {a | Deg d (fun z ↦ a (p z))}
    zero_mem' := Deg.const 0
    add_mem' := fun a b ↦ Deg.add a b
    smul_mem' := fun a _ q ↦ Deg.left q a }
  change l ∈ S
  by_contra ne
  obtain ⟨w,nz,e⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ne inferInstance
  obtain ⟨v,rfl⟩ := (Module.evalEquiv k V).surjective w
  have zero : v = 0 := by
    apply sep
    intro i
    have mem : Module.evalEquiv k V v (s i) ∈ S.map (Module.evalEquiv k V v) := ⟨s i,h i,rfl⟩
    rwa [e,Submodule.mem_bot] at mem
  simp [zero] at nz

end DimensionGrowth.SharpTest

