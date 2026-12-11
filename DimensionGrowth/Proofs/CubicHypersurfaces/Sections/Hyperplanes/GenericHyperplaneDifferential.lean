/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneIncidence
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Group.Irreducible.Lemmas
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Nonvanishing of a derivative of the generic hyperplane equation over
the algebraic closure of the parameter field, in every characteristic. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- In characteristic p the monomials of a polynomial with zero gradient
have all exponents divisible by p. Over an algebraically closed field
the polynomial is then a p-th power. -/
private theorem zeroGradient_isPower [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (F : Poly k n) (van : ∀ i,pderiv i F = 0) : ∃ H : Poly k n, H^p = F := by
  classical
  have divs (m) (hm : m ∈ F.support) (i : Fin n) : p ∣ m i := by
    by_cases zero : m i=0
    · simp [zero]
    obtain ⟨b,rfl⟩ := le_iff_exists_add'.mp (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr zero))
    have cv := congrArg (fun A : Poly k n ↦ A.coeff b) (van i)
    change (pderiv i F).coeff b = 0 at cv
    rw [coeff_pderiv] at cv
    have cast := (mul_eq_zero.mp cv).resolve_left (mem_support_iff.mp hm)
    apply (CharP.cast_eq_zero_iff k p _).mp
    simpa using cast
  let root (m : Fin n →₀ ℕ) := m.mapRange (·/p) (Nat.zero_div _)
  have exponents (m) (hm : m ∈ F.support) : p • root m = m := by
    ext i
    change p*(m i / p) = m i
    exact Nat.mul_div_cancel' (divs m hm i)
  choose b hb using fun m : Fin n →₀ ℕ ↦ IsAlgClosed.exists_pow_nat_eq (F.coeff m) (Fact.out (p:=p.Prime)).pos
  let H := ∑ m ∈ F.support,monomial (root m) (b m)
  refine ⟨H,?_⟩
  change frobenius (Poly k n) p H = F
  rw [show H = _ from rfl,map_sum]
  conv_rhs => rw [←support_sum_monomial_coeff F]
  apply Finset.sum_congr rfl
  intro m hm
  change (monomial (root m) (b m))^p = monomial m (F.coeff m)
  rw [monomial_pow,exponents m hm,hb]

theorem algebraicallyClosed_irreducible_exists_pderiv [IsAlgClosed k] {F : Poly k n}
    (irr : Irreducible F) : ∃ i, pderiv i F ≠ 0 := by
  by_contra! van
  rcases CharP.exists' k with zero | ⟨p,prime,cp⟩
  · let _ := zero
    have eq := eq_C_constantCoeff_of_forall_pderiv_eq_zero van
    have nz : constantCoeff F ≠ 0 := fun z ↦ irr.ne_zero (eq.trans (by rw [z,map_zero]))
    exact irr.not_isUnit (eq ▸ (isUnit_iff_ne_zero.mpr nz).map C)
  · let _ := prime
    let _ := cp
    obtain ⟨H,eq⟩ := zeroGradient_isPower p F van
    exact not_irreducible_pow prime.out.ne_one (eq ▸ irr)

theorem parallelHyperplaneSlice_pderiv {R : Type} [CommRing R] {r : ℕ} (w : Vec R r)
    (t : R) (F : Poly R (r+1)) (i : Fin r) :
    pderiv i (parallelHyperplaneSlice w t F) =
      C (w i)*parallelHyperplaneSlice w t (pderiv 0 F) + parallelHyperplaneSlice w t (pderiv i.succ F) := by
  classical
  simp [parallelHyperplaneSlice,pderiv_aeval,Fin.sum_univ_succ,Derivation.leibniz,pderiv_X,
    Pi.single_apply,Finset.sum_ite_eq',mul_comm]

private theorem incidence_specialize (F : Poly k (n+1)) (w : Vec (Alg k) n) (t : Alg k) :
    map (eval₂Hom (algebraMap k (Alg k)) (Fin.cons t w)) (hyperplaneIncidencePolynomial F) =
      parallelHyperplaneSlice w t (geometric F) := by
  let j := algebraMap k (Alg k)
  let θ := eval₂Hom j (Fin.cons t w : Vec (Alg k) (n+1))
  have cn : θ.comp C = j := by ext b; exact eval₂Hom_C j (Fin.cons t w) b
  have coordinate (i : Fin (n+1)) : θ (X i) = (Fin.cons t w : Vec (Alg k) (n+1)) i := eval₂Hom_X' ..
  change map θ _ = _
  rw [hyperplaneIncidencePolynomial_map,cn,coordinate,Fin.cons_zero]
  exact congrArg (fun v ↦ parallelHyperplaneSlice v t (geometric F)) (funext fun i ↦ (coordinate i.succ).trans (Fin.cons_succ ..))

/-- The generic hyperplane equation retains a nonzero Jacobian derivative
over the algebraic closure of its parameter function field. -/
theorem genericHyperplaneSlice_exists_pderiv {F : Poly k ((n+1)+1)} (irr : Irreducible (geometric F)) :
    ∃ i, pderiv i (genericHyperplaneSlice F) ≠ 0 := by
  by_contra! van
  let S := Poly k ((n+1)+1)
  let ι := genericHyperplaneMap k (n+1)
  have inj : Function.Injective ι := (algebraMap (FractionRing S) (Alg (FractionRing S))).injective.comp
    (IsFractionRing.injective S (FractionRing S))
  have universal (i : Fin (n+1)) : pderiv i (hyperplaneIncidencePolynomial F) = 0 := by
    apply (map_injective ι inj)
    rw [map_zero,←pderiv_map,hyperplaneIncidencePolynomial_map]
    exact van i
  let f := geometric F
  have value (x : Vec (Alg k) ((n+1)+1)) (w : Vec (Alg k) (n+1)) (i : Fin (n+1)) :
      w i * eval x (pderiv 0 f) + eval x (pderiv i.succ f) = 0 := by
    let y := Fin.tail x
    let t := x 0-eval y (linForm w)
    have v : pderiv i (parallelHyperplaneSlice w t f) = 0 := by
      rw [←incidence_specialize F,pderiv_map,universal,map_zero]
    have on := congrArg (eval y) v
    have coord : Fin.cons (t+eval y (linForm w)) y = x := by
      rw [show t+eval y (linForm w)=x 0 from sub_add_cancel ..,Fin.cons_self_tail]
    simpa only [parallelHyperplaneSlice_pderiv,map_add,map_mul,eval_C,parallelHyperplaneSlice_eval,coord,map_zero]
      using on
  have tail (i : Fin (n+1)) : pderiv i.succ f = 0 := MvPolynomial.funext fun x ↦ by
    simpa using value x 0 i
  have head : pderiv 0 f = 0 := MvPolynomial.funext fun x ↦ by
    have hv := value x (fun _ ↦ (1 : Alg k)) (0 : Fin (n+1))
    rw [tail (0 : Fin (n+1)),map_zero,add_zero,one_mul] at hv
    simpa only [map_zero] using hv
  obtain ⟨j,nj⟩ := algebraicallyClosed_irreducible_exists_pderiv irr
  exact nj (Fin.cases head tail j)

end DimensionGrowth
