/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DropTerm
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d e r : ℕ}

theorem reducedDegree [Infinite k] {f q : Vec k n → Polynomial k}
    (hf : ∀ z, (f z).natDegree ≤ 4) (hq : ∀ z, (q z).natDegree ≤ 3+m)
    (df : ∀ a, Deg d (fun z ↦ (f z).eval a)) (dq : ∀ a, Deg e (fun z ↦ (q z).eval a))
    (a : k) : Deg (e + m*d) (fun z ↦ (reduceFour (f z) (q z) m).eval a) := by
  induction m generalizing e q with
  | zero => simpa [reduceFour] using dq a
  | succ m ih =>
    have step (u : k) : Deg (d+e) (fun z ↦ (dropTerm (f z) (q z) m).eval u) := by
      simp only [dropEval]
      exact ((univariateCoeff f hf df 4).mul (dq u)).sub
        (((univariateCoeff q hq dq (4+m)).mul ((df u).left (u^m))).up (by omega))
    have cap (z) := dropBound (hf z) (i:=m) (q:=q z) (by have := hq z;omega)
    rw [Nat.succ_mul]
    exact (ih cap step).up (by omega)

theorem reduceHit [IsAlgClosed k] {f p : Polynomial k}
    (hf : f.natDegree ≤ 4) (hp : p.natDegree ≤ m) (nz : f.coeff 4 ≠ 0)
    (hit : (reduceFour f (p^4) (4*m)).eval 0 ≠ 0) :
    ∃ t, f.eval t = 0 ∧ p.eval t ≠ 0 := by
  by_contra! van
  have de := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hf nz
  have nf : f ≠ 0 := by intro z; simp [z] at de
  have dvd := reduceDvd (m:=4*m) (powerRoots hf nf van)
  have cap := reduceBound (q:=p^4) (m:=4*m) hf (by rw [Polynomial.natDegree_pow];omega)
  obtain ⟨u,e⟩ := dvd
  have nu : u ≠ 0 := by intro z; rw [e,z,mul_zero,Polynomial.eval_zero] at hit; contradiction
  rw [e,Polynomial.natDegree_mul nf nu] at cap
  omega

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticMarkedRoot : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] {n d m : ℕ} (f p : Vec k n → Polynomial k) (w : Vec k n),
    (∀ z, (f z).natDegree ≤ 4) → (∀ z, (p z).natDegree ≤ m) →
    (∀ t, Deg d (fun z ↦ (f z).eval t)) → (∀ t, Deg d (fun z ↦ (p z).eval t)) →
    (f w).eval 0 = 0 → (f w).coeff 4 ≠ 0 → (p w).eval 0 ≠ 0 →
    ∃ R : Poly k n, R.totalDegree ≤ (4*m+5)*d ∧ eval w R ≠ 0 ∧
      ∀ z, eval z R ≠ 0 → ∃ t, (f z).eval t = 0 ∧ (p z).eval t ≠ 0

theorem Result.quarticMarkedRoot : Claim.quarticMarkedRoot := by
  intro k _ _ n d m f p w hf hp df dp z nz hit
  have cap (x) : ((p x)^4).natDegree ≤ 3+4*m := by
    rw [Polynomial.natDegree_pow]
    have := hp x
    omega
  have deg (a) : Deg (d*4) (fun z ↦ ((p z)^4).eval a) := by
    simp only [Polynomial.eval_pow]
    exact (dp a).pow _
  have bound := (univariateCoeff f hf df 4).mul (reducedDegree hf cap df deg 0)
  obtain ⟨R,dr,e⟩ := bound.up (show d+(d*4+4*m*d) ≤ (4*m+5)*d by apply le_of_eq;ring)
  refine ⟨R,dr,?_,?_⟩
  · rw [e]
    exact mul_ne_zero nz (reduceEval z nz (by rw [Polynomial.eval_pow];exact pow_ne_zero _ hit))
  intro y hy
  rw [e] at hy
  exact reduceHit (hf y) (hp y) (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)

end DimensionGrowth
