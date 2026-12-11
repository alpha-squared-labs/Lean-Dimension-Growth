/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverLocalJets
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! At a potentially singular residue point a finite monic projection of
degree d costs at most d copies of the smooth base Taylor basis. The
column bound is uniform in the number of rows and the precision. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical BigOperators Polynomial
namespace DimensionGrowth

/-- Power-ideal approximations in affine n-space at a fixed residue.
The smooth graph X₀=0 identifies these with the existing Taylor basis
in exactly n parameters. -/
theorem affineSpace_residueJets {R k : Type} [CommRing R] [Field k] {m n : ℕ}
    (red : R →+* k) (surj : Function.Surjective red) (x : Fin m → Vec R n)
    (b : Vec k n) (same : ∀ i, red ∘ x i = b) (o : Fin m) (q : ℕ) :
    ∃ V : (Fin n →₀ ℕ) → Fin m → R, ∀ f : Poly R n, ∃ c : (Fin n →₀ ℕ) → R,
      ∀ i, eval (x i) f - ∑ d ∈ jetExponents n q, c d*V d i ∈ (RingHom.ker red)^q := by
  let z (i : Fin m) : Vec R (n+1) := Fin.cons (0:R) (x i)
  have ctx : jetContext red (X (0:Fin (n+1))) z := by
    refine ⟨fun i ↦ by simp [z],Fin.cons 0 b,fun i j ↦ ?_,0,?_⟩
    · cases j using Fin.cases with
      | zero => simp [z]
      | succ j => exact congrFun (same i) j
    · simp
  obtain ⟨V,gen⟩ := smoothJetGenerators surj ctx o 0 q
  refine ⟨V,fun f ↦ ?_⟩
  obtain ⟨c,hc⟩ := gen (rename Fin.succ f)
  exact ⟨c,fun i ↦ by simpa only [pow_zero,one_mul,Nat.mul_zero,Nat.zero_add,eval_rename,
    Function.comp_def,z,Fin.cons_succ] using hc i⟩

/-- An integral monic equation in one fibre coordinate bounds the
evaluation columns even at a singular residue. Only the n base
coordinates need to coincide modulo the prime. -/
theorem monicFibre_residueJets {R k : Type} [CommRing R] [Nontrivial R] [Field k] {m n δ : ℕ}
    (red : R →+* k) (surj : Function.Surjective red) (x : Fin m → Vec R n)
    (b : Vec k n) (same : ∀ i, red ∘ x i = b) (y : Fin m → R)
    (g : Polynomial (Poly R n)) (monic : g.Monic) (degree : g.natDegree = δ) (positive : 0 < δ)
    (on : ∀ i, g.eval₂ (eval (x i)) (y i) = 0) (o : Fin m) (q : ℕ) :
    ∃ V : Fin δ → (Fin n →₀ ℕ) → Fin m → R, ∀ G : Polynomial (Poly R n),
      ∃ c : Fin δ → (Fin n →₀ ℕ) → R, ∀ i, G.eval₂ (eval (x i)) (y i) -
        ∑ j : Fin δ, ∑ d ∈ jetExponents n q, c j d*V j d i ∈ (RingHom.ker red)^q := by
  obtain ⟨M,base⟩ := affineSpace_residueJets red surj x b same o q
  refine ⟨fun j d i ↦ M d i*(y i)^j.val,fun G ↦ ?_⟩
  let rem := G %ₘ g
  have lower : rem.natDegree < δ := by
    rw [← degree]
    apply Polynomial.natDegree_modByMonic_lt _ monic
    intro eq
    simp [eq] at degree
    omega
  choose c approx using fun j : Fin δ ↦ base (rem.coeff j.val)
  refine ⟨c,fun i ↦ ?_⟩
  have value : G.eval₂ (eval (x i)) (y i) = ∑ j : Fin δ, eval (x i) (rem.coeff j.val)*(y i)^j.val := by
    calc
      _ = rem.eval₂ (eval (x i)) (y i) := (Polynomial.eval₂_modByMonic_eq_self_of_root (on i)).symm
      _ = _ := by
        rw [Polynomial.eval₂_eq_sum_range' _ lower]
        exact (Fin.sum_univ_eq_sum_range (fun j ↦ eval (x i) (rem.coeff j)*(y i)^j) δ).symm
  rw [value,← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro j _
  have mem := ((RingHom.ker red)^q).mul_mem_right ((y i)^j.val) (approx j i)
  convert mem using 1
  simp only [sub_mul,Finset.sum_mul,mul_assoc]

/-- A leading constant which is a unit only at the chosen prime suffices.
Integral normalization makes a·y integral over the base, and an inverse
of a at the required precision restores the original y-evaluations. -/
theorem unitLeadingFibre_residueJets {R k : Type} [CommRing R] [Nontrivial R] [Field k] {m n δ : ℕ}
    (red : R →+* k) (surj : Function.Surjective red) (x : Fin m → Vec R n)
    (b : Vec k n) (same : ∀ i, red ∘ x i = b) (y : Fin m → R)
    (g : Polynomial (Poly R n)) (a : R) (leading : g.leadingCoeff = MvPolynomial.C a)
    (unit : red a ≠ 0) (degree : g.natDegree = δ) (positive : 0 < δ)
    (on : ∀ i, g.eval₂ (eval (x i)) (y i) = 0) (o : Fin m) (q : ℕ) :
    ∃ V : Fin δ → (Fin n →₀ ℕ) → Fin m → R, ∀ G : Polynomial (Poly R n),
      ∃ c : Fin δ → (Fin n →₀ ℕ) → R, ∀ i, G.eval₂ (eval (x i)) (y i) -
        ∑ j : Fin δ, ∑ d ∈ jetExponents n q, c j d*V j d i ∈ (RingHom.ker red)^q := by
  have pos : 1 ≤ g.natDegree := degree ▸ positive
  have ng : g ≠ 0 := by rintro rfl; simp at pos
  have root (i) : g.integralNormalization.eval₂ (eval (x i)) (a*y i) = 0 := by
    simpa only [leading,eval_C,on i,mul_zero] using
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul (p := g) pos (eval (x i)) (y i)
  obtain ⟨V,gen⟩ := monicFibre_residueJets red surj x b same (fun i ↦ a*y i) g.integralNormalization
    (Polynomial.monic_integralNormalization ng) (g.natDegree_integralNormalization.trans degree) positive root o q
  obtain ⟨w,inv⟩ := projectiveResidue_inverseModPow red surj a unit q
  refine ⟨V,fun G ↦ ?_⟩
  let B := G.comp (Polynomial.C (MvPolynomial.C w)*Polynomial.X)
  obtain ⟨c,approx⟩ := gen B
  refine ⟨c,fun i ↦ ?_⟩
  have diff : y i-w*(a*y i) ∈ (RingHom.ker red)^q := by
    convert ((RingHom.ker red)^q).mul_mem_right (y i) inv using 1
    ring
  obtain ⟨v,eq⟩ := Polynomial.sub_dvd_eval_sub (y i) (w*(a*y i)) (G.map (eval (x i)))
  rw [Polynomial.eval_map,Polynomial.eval_map] at eq
  have mem : G.eval₂ (eval (x i)) (y i)-G.eval₂ (eval (x i)) (w*(a*y i)) ∈ (RingHom.ker red)^q :=
    eq ▸ ((RingHom.ker red)^q).mul_mem_right v diff
  have val : B.eval₂ (eval (x i)) (a*y i) = G.eval₂ (eval (x i)) (w*(a*y i)) := by
    simp [B,Polynomial.eval₂_comp]
  have hz := approx i
  rw [val] at hz
  simpa only [sub_add_sub_cancel] using ((RingHom.ker red)^q).add_mem mem hz

end DimensionGrowth
