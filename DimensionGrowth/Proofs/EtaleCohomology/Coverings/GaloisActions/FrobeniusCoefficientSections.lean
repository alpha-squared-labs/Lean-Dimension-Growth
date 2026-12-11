/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic

/-! Coefficient sections in a polynomial ring. For a residue exponent
`a`, retain the coefficients at `Q • b + a` as the coefficients of a
new polynomial in `b`. This splits the ring into its monomial basis over
the subring of polynomials in the Q-th powers of the variables. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] {n : ℕ}

/-- Extraction of one residue class of monomial exponents. -/
def exponentSection (Q : ℕ) (hQ : 0<Q) (a : Fin n →₀ ℕ) : Poly k n →ₗ[k] Poly k n :=
  let E : Poly k n ≃ₗ[k] ((Fin n →₀ ℕ) →₀ k) := AddMonoidAlgebra.coeffLinearEquiv k
  E.symm.toLinearMap ∘ₗ Finsupp.lcomapDomain (fun b ↦ Q • b + a) (by
    intro b c eq
    ext i
    have h := congrArg (fun s : Fin n →₀ ℕ ↦ s i) eq
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,add_left_inj] at h
    exact Nat.eq_of_mul_eq_mul_left hQ h) ∘ₗ E.toLinearMap

@[simp] theorem exponentSection_coeff (Q : ℕ) (hQ : 0<Q) (a b : Fin n →₀ ℕ) (F : Poly k n) :
    (exponentSection Q hQ a F).coeff b = F.coeff (Q • b + a) := rfl

/-- The degree estimate retains the factor Q, independently of the
field, polynomial and residue class of exponents. -/
theorem exponentSection_degree (Q : ℕ) (hQ : 0<Q) (a : Fin n →₀ ℕ) (F : Poly k n) :
    Q*(exponentSection Q hQ a F).totalDegree ≤ F.totalDegree := by
  let g := exponentSection Q hQ a F
  by_cases zero : g=0
  · change Q*g.totalDegree ≤ _
    simp [zero]
  obtain ⟨b,hb,top⟩ := g.support.exists_max_image (fun e ↦ e.degree) (support_nonempty.mpr zero)
  have nz := mem_support_iff.mp hb
  have occurs : Q • b + a ∈ F.support := mem_support_iff.mpr nz
  have deg := le_totalDegree occurs
  change (Q • b + a).degree ≤ F.totalDegree at deg
  simp only [map_add,map_nsmul,nsmul_eq_mul,Nat.cast_id] at deg
  have eq : g.totalDegree=b.degree := le_antisymm (Finset.sup_le top) (le_totalDegree hb)
  change Q*g.totalDegree ≤ _
  rw [eq]
  omega

/-- In a homogeneous polynomial, all exponents in a given residue
class have the same quotient degree. -/
theorem exponentSection_homogeneous (Q : ℕ) (hQ : 0<Q) (a : Fin n →₀ ℕ)
    {F : Poly k n} {d : ℕ} (hom : F.IsHomogeneous d) :
    let G := exponentSection Q hQ a F
    G.IsHomogeneous G.totalDegree := by
  intro G
  by_cases zero : G=0
  · rw [zero]; exact isHomogeneous_zero ..
  obtain ⟨b,hb,top⟩ := G.support.exists_max_image (fun s ↦ s.degree) (support_nonempty.mpr zero)
  have eq : G.totalDegree=b.degree := le_antisymm (Finset.sup_le top) (le_totalDegree hb)
  have weight (c : Fin n →₀ ℕ) (occurs : G.coeff c ≠ 0) : Q*c.degree+a.degree=d := by
    have sum : (Q • c + a).degree=d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hom (show F.coeff (Q • c + a)≠0 from occurs)
    simpa only [map_add,map_nsmul,nsmul_eq_mul,Nat.cast_id] using sum
  intro c hc
  have same := (weight c hc).trans (weight b (mem_support_iff.mp hb)).symm
  have deg := Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel same)
  rw [eq,←deg,Finsupp.degree_eq_weight_one]; rfl

/-- Every nonzero polynomial has a nonzero section with all digits
strictly less than Q. -/
theorem exists_exponentSection_ne_zero (Q : ℕ) (hQ : 0<Q) (F : Poly k n) (nz : F≠0) :
    ∃ a : Fin n →₀ ℕ, (∀ i, a i < Q) ∧ exponentSection Q hQ a F ≠ 0 := by
  obtain ⟨s,hs⟩ := exists_coeff_ne_zero nz
  let a := Finsupp.equivFunOnFinite.symm (fun i ↦ s i % Q)
  let b := Finsupp.equivFunOnFinite.symm (fun i ↦ s i / Q)
  have eq : Q • b + a = s := by
    ext i
    change Q*(s i/Q)+s i%Q=s i
    exact Nat.div_add_mod ..
  refine ⟨a,fun i ↦ Nat.mod_lt _ hQ,fun z ↦ hs ?_⟩
  rw [←eq,←exponentSection_coeff Q hQ a b F,z]
  rfl

/-- Moving one full block in a variable raises the corresponding
variable of the extracted polynomial by one. -/
theorem exponentSection_mul_X_pow (Q : ℕ) (hQ : 0<Q) (a : Fin n →₀ ℕ)
    (digits : ∀ i, a i < Q) (F : Poly k n) (i : Fin n) :
    exponentSection Q hQ a (F*X i^Q) = exponentSection Q hQ a F*X i := by
  ext b
  by_cases pos : 1 ≤ b i
  · obtain ⟨c,rfl⟩ := le_iff_exists_add'.mp (Finsupp.single_le_iff.mpr pos)
    have eq : Q • (c + Finsupp.single i 1) + a = (Q • c + a) + Finsupp.single i Q := by
      simp only [smul_add,Finsupp.smul_single,nsmul_eq_mul,Nat.cast_id,mul_one,add_right_comm]
    rw [exponentSection_coeff,eq,X_pow_eq_monomial,coeff_mul_monomial,mul_one,coeff_mul_X,exponentSection_coeff]
  · have small : ¬ Finsupp.single i Q ≤ Q • b + a := by
      intro le
      have bound := Finsupp.single_le_iff.mp le
      exact (not_le.mpr (digits i)) (by
        simpa only [Finsupp.add_apply,Finsupp.smul_apply,show b i=0 by omega,smul_zero,zero_add] using bound)
    rw [exponentSection_coeff,X_pow_eq_monomial,coeff_mul_monomial',ite_eq_right small,coeff_mul_X']
    simp [show b i=0 by omega]

end DimensionGrowth
