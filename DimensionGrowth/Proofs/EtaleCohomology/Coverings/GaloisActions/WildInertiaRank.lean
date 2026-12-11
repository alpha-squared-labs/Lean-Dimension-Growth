/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Sources
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzStableLattice
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The finite wild-image criterion used before the additive twist in `Claim.scalarDilation`. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth

/-- A positive-degree monic factor of the odd prime cyclotomic polynomial over
the binary field gives a finite algebra containing an element of order `p`. -/
private theorem prime_le_two_pow_factor {p : ℕ} [Fact p.Prime] (odd : ¬ 2 ∣ p)
    {f : (ZMod 2)[X]} (monic : f.Monic) (pos : 0 < f.natDegree)
    (factor : f ∣ cyclotomic p (ZMod 2)) : p ≤ 2 ^ f.natDegree := by
  let A := AdjoinRoot f
  let z : A := AdjoinRoot.root f
  have : Nontrivial A := AdjoinRoot.nontrivial f (by
    rw [degree_eq_natDegree monic.ne_zero]
    exact_mod_cast pos.ne')
  let basis := AdjoinRoot.powerBasisAux' monic
  let : Fintype A := Fintype.ofEquiv _ basis.equivFun.toEquiv.symm
  have vanish : aeval z f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have cyclo := aeval_eq_zero_of_dvd_aeval_eq_zero factor vanish
  have powZero := aeval_eq_zero_of_dvd_aeval_eq_zero
    (cyclotomic.dvd_X_pow_sub_one p (ZMod 2)) cyclo
  have hp : z ^ p = 1 := by simpa [sub_eq_zero] using powZero
  have hne : z ≠ 1 := by
    intro eq
    rw [eq, aeval_def, eval₂_one_cyclotomic_prime] at cyclo
    have nonzero : (p : ZMod 2) ≠ 0 := fun h ↦ odd ((CharP.cast_eq_zero_iff _ 2 p).mp h)
    exact nonzero ((algebraMap (ZMod 2) A).injective (by simpa using cyclo))
  calc
    p = orderOf z := (orderOf_eq_prime hp hne).symm
    _ ≤ Fintype.card A := orderOf_le_card_univ
    _ = 2 ^ f.natDegree := by
      rw [Fintype.card_congr basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The degree of a primitive odd prime root over the 2-adics bounds the
prime. Reduction of its integral minimal polynomial retains its degree. -/
theorem padicTwo_primitiveRoot_degree {p : ℕ} [hp : Fact p.Prime] (odd : ¬ 2 ∣ p)
    {ζ : AlgebraicClosure ℚ_[2]} (primitive : IsPrimitiveRoot ζ p) :
    p ≤ 2 ^ (minpoly ℚ_[2] ζ).natDegree := by
  let R := ℤ_[2]
  have : Module.IsTorsionFree R (AlgebraicClosure ℚ_[2]) :=
    Module.IsTorsionFree.trans ℚ_[2]
  have integral : IsIntegral R ζ :=
    ⟨X ^ p - 1, monic_X_pow_sub_one hp.out.ne_zero, by simp [primitive.pow_eq_one]⟩
  let f := minpoly R ζ
  have monic : f.Monic := minpoly.monic integral
  have div : f ∣ cyclotomic p R := by
    apply minpoly.isIntegrallyClosed_dvd integral
    simpa only [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def] using
      primitive.isRoot_cyclotomic hp.out.pos
  have reduced := map_dvd (PadicInt.toZMod (p := 2)) div
  rw [map_cyclotomic] at reduced
  have pos : 0 < (f.map PadicInt.toZMod).natDegree := by
    rw [monic.natDegree_map]
    exact minpoly.natDegree_pos integral
  have bound := prime_le_two_pow_factor odd (monic.map _) pos reduced
  rw [monic.natDegree_map] at bound
  rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[2] integral, monic.natDegree_map]

/-- A prime-order endomorphism over the 2-adics is the identity if its
dimension is too small to accommodate a primitive eigenvalue. -/
theorem padicTwo_endomorphism_eq_one {p d : ℕ} [hp : Fact p.Prime]
    (odd : ¬ 2 ∣ p) (large : 2 ^ d < p)
    (T : Module.End ℚ_[2] (Vec ℚ_[2] d)) (torsion : T ^ p = 1) : T = 1 := by
  have coprime : IsCoprime T.charpoly (cyclotomic p ℚ_[2]) := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ_[2] (AlgebraicClosure ℚ_[2]) _ _).2
    intro ζ
    by_cases root : aeval ζ T.charpoly = 0
    · right
      intro hζ
      have primitive : IsPrimitiveRoot ζ p := by
        apply (isRoot_cyclotomic_iff_charZero hp.out.pos).mp
        simpa only [aeval_def, eval₂_eq_eval_map, map_cyclotomic, IsRoot.def] using hζ
      have degree := natDegree_le_of_dvd (minpoly.dvd ℚ_[2] ζ root) T.charpoly_monic.ne_zero
      rw [T.charpoly_natDegree, Module.finrank_fin_fun] at degree
      exact large.not_ge ((padicTwo_primitiveRoot_degree odd primitive).trans
        (Nat.pow_le_pow_right (by decide) degree))
    · exact Or.inl root
  have divides : minpoly ℚ_[2] T ∣ cyclotomic p ℚ_[2] * (X - 1) := by
    rw [cyclotomic_prime_mul_X_sub_one]
    apply minpoly.dvd
    simp [torsion]
  have linear := (coprime.of_isCoprime_of_dvd_left T.minpoly_dvd_charpoly).dvd_of_dvd_mul_left divides
  have zero := aeval_eq_zero_of_dvd_aeval_eq_zero linear (minpoly.aeval ℚ_[2] T)
  simpa [sub_eq_zero] using zero

/-- The wild inertia bound in `singularAtInfinity` for finite rational 2-adic representations.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Lemma 7. -/
theorem finiteWildImage_trivial (d p : ℕ) (prime : p.Prime) (large : 2 ^ d < p)
    (G : Type) [Group G] [Fintype G] (wild : IsPGroup p G)
    (ρ : G →* (Vec ℚ_[2] d ≃ₗ[ℚ_[2]] Vec ℚ_[2] d)) (g : G) : ρ g = 1 := by
  by_cases zero : d = 0
  · subst d
    exact Subsingleton.elim _ _
  have : Fact p.Prime := ⟨prime⟩
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have lower : 1 < 2 ^ d := Nat.one_lt_pow zero (by decide)
  have different : 2 ≠ p := by omega
  let σ : Representation ℚ_[2] G (Vec ℚ_[2] d) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
  apply LinearEquiv.toLinearMap_injective
  exact Katz.rational_action_trivial different (Or.inl large) (fun U ↦ wild.to_quotient U.toSubgroup)
    σ (fun _ ↦ continuous_of_discreteTopology) g

end DimensionGrowth
