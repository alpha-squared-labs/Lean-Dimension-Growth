/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneReduced
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Absolute irreducibility at a rational smooth point over an arbitrary
field. Over an imperfect field the coefficients of a conjugation-fixed
factor need only descend after a power of the exponential characteristic. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem fixedScalar_pow_mem (q : ℕ) [ExpChar k q] {x : Alg k}
    (fixed : ∀ σ : Alg k ≃ₐ[k] Alg k, σ x=x) :
    ∃ r : ℕ, x ^ q^r ∈ (algebraMap k (Alg k)).range := by
  classical
  apply (minpoly.natSepDegree_eq_one_iff_pow_mem q).mp
  rw [Polynomial.natSepDegree_eq_of_isAlgClosed (Alg k),Finset.card_eq_one]
  refine ⟨x,Finset.ext fun y ↦ ?_⟩
  rw [Multiset.mem_toFinset,Polynomial.mem_aroots,Finset.mem_singleton]
  constructor
  · rintro ⟨_,hy⟩
    obtain ⟨σ,h⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x) hy
    exact h.symm.trans (fixed σ)
  · intro eq
    subst y
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),minpoly.aeval k x⟩

/-- A polynomial fixed by all automorphisms of an algebraic closure
descends after a single Frobenius power, in all characteristics. -/
theorem fixedPolynomial_frobeniusDescent (q : ℕ) [ExpChar k q] (H : Poly (Alg k) n)
    (fixed : ∀ σ : Alg k ≃ₐ[k] Alg k, map σ.toRingEquiv.toRingHom H=H) :
    ∃ (r : ℕ) (A : Poly k n), geometric A=H^(q^r) := by
  classical
  let φ := algebraMap k (Alg k)
  let _ : ExpChar (Alg k) q := expChar_of_injective_algebraMap φ.injective q
  have scalar (m) (σ : Alg k ≃ₐ[k] Alg k) : σ (H.coeff m) = H.coeff m := by
    change σ.toRingEquiv.toRingHom (H.coeff m) = H.coeff m
    simpa only [coeff_map] using congrArg (fun P : Poly (Alg k) n ↦ P.coeff m) (fixed σ)
  choose r c hc using fun m ↦ fixedScalar_pow_mem q (scalar m)
  let e := H.support.sup r
  have val (m) (hm : m∈H.support) : φ (c m ^ q^(e-r m)) = (H.coeff m) ^ q^e := by
    change algebraMap k (Alg k) _ = _
    rw [map_pow,hc,←pow_mul,←pow_add,Nat.add_sub_of_le (Finset.le_sup hm : r m≤e)]
  let A := ∑ m ∈ H.support,monomial ((q^e) • m) (c m^q^(e-r m))
  refine ⟨e,A,?_⟩
  change map φ A = H ^ q^e
  rw [show A = _ from rfl,map_sum]
  conv_rhs => rw [←support_sum_monomial_coeff H,sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_monomial,monomial_pow,val m hm]

private theorem factorThroughPoint (x : Vec k n) (F : Poly k n) (nz : F≠0) (van : eval x F=0) :
    ∃ A B : Poly k n, Irreducible A ∧ F=A*B ∧ eval x A=0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (nz rfl).elim
  | unit u hu => exact ((hu.map (eval x)).ne_zero van).elim
  | mul b a nb irr ih =>
    rw [map_mul,mul_eq_zero] at van
    rcases van with ha | hb
    · exact ⟨a,b,irr,rfl,ha⟩
    · obtain ⟨A,B,ia,eq,on⟩ := ih nb hb
      exact ⟨A,a*B,ia,by rw [eq]; ring,on⟩

private theorem normalizedFactor_fixed (F : Poly k n) (p : Vec k n) (A B : Poly (Alg k) n)
    (ia : Irreducible A) (factor : geometric F = A*B) (on : eval (algebraMap k (Alg k) ∘ p) A=0)
    (off : eval (algebraMap k (Alg k) ∘ p) B≠0) {m} (monic : A.coeff m=1) :
    (∀ σ : Alg k ≃ₐ[k] Alg k, map σ.toRingEquiv.toRingHom A=A) ∧
    (∀ σ : Alg k ≃ₐ[k] Alg k, map σ.toRingEquiv.toRingHom B=B) := by
  let y := algebraMap k (Alg k) ∘ p
  have fixedModel (σ : Alg k ≃ₐ[k] Alg k) : map σ.toRingEquiv.toRingHom (geometric F) = geometric F := by
    change map _ (map _ F)=_
    rw [map_map]
    exact congrArg (fun φ ↦ map φ F) (RingHom.ext fun c ↦ σ.commutes c)
  have stable (σ : Alg k ≃ₐ[k] Alg k) : map σ.toRingEquiv.toRingHom A = A := by
    let e := mapEquiv (Fin n) σ.toRingEquiv
    have ir : Irreducible (e A) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr ia
    have fixY : σ.toRingEquiv.toRingHom ∘ y = y := funext fun i ↦ σ.commutes (p i)
    have h := MvPolynomial.map_eval σ.toRingEquiv.toRingHom y A
    rw [fixY,show eval y A=0 from on,map_zero] at h
    have through : eval y (e A) = 0 := h.symm
    have div : e A ∣ A*B := by
      have v := map_dvd e.toRingHom (show A ∣ geometric F from ⟨B,factor⟩)
      change e A ∣ map σ.toRingEquiv.toRingHom (geometric F) at v
      rwa [fixedModel,factor] at v
    have ab : e A ∣ A := (ir.prime.dvd_or_dvd div).resolve_right fun ⟨T,eq⟩ ↦ off (by rw [eq,map_mul,through,zero_mul])
    obtain ⟨u,eq⟩ := ir.associated_of_dvd ia ab
    obtain ⟨c,_,hu⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    have scaled : C c * e A = A := by rw [mul_comm,←hu]; exact eq
    have ce : (e A).coeff m=1 := by
      change (map σ.toRingEquiv.toRingHom A).coeff m=1
      rw [coeff_map,monic,map_one]
    have cv := congrArg (fun P : Poly (Alg k) n ↦ P.coeff m) scaled
    rw [coeff_C_mul,ce,monic,mul_one] at cv
    change e A=A
    simpa only [cv,map_one,one_mul] using scaled
  refine ⟨stable,fun σ ↦ ?_⟩
  apply mul_left_cancel₀ ia.ne_zero
  have eq := congrArg (map σ.toRingEquiv.toRingHom) factor
  rwa [fixedModel,map_mul,stable,factor,eq_comm] at eq

/-- An irreducible polynomial with a rational smooth zero is absolutely
irreducible, including over imperfect coefficient fields. -/
theorem geometric_irreducible_of_smoothRationalPoint (F : Poly k (n+1)) (irr : Irreducible F)
    (p : Vec k (n+1)) (on : eval p F=0) {i} (smooth : eval p (pderiv i F)≠0) :
    Irreducible (geometric F) := by
  classical
  let φ := algebraMap k (Alg k)
  let y := φ ∘ p
  have evaluated (f : Poly k (n+1)) : eval y (geometric f) = φ (eval p f) := (MvPolynomial.map_eval φ p f).symm
  have nz : geometric F ≠ 0 := (map_ne_zero_iff _ (map_injective φ φ.injective)).mpr irr.ne_zero
  obtain ⟨H,T,iH,factor,hon⟩ := factorThroughPoint y (geometric F) nz (by rw [evaluated,on,map_zero])
  have tof : eval y T ≠0 := by
    intro z
    have df : eval y (pderiv i (geometric F)) ≠ 0 := by
      change eval y (pderiv i (map φ F)) ≠ 0
      rw [pderiv_map]
      exact (evaluated (pderiv i F) ▸ (map_ne_zero_iff φ φ.injective).mpr smooth)
    apply df
    rw [factor,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hon,z]
    ring
  obtain ⟨m,hm⟩ := exists_coeff_ne_zero iH.ne_zero
  let c := H.coeff m
  let A := C c⁻¹*H
  let B := C c*T
  have ia : Irreducible A := (irreducible_isUnit_mul ((inv_ne_zero hm).isUnit.map C)).mpr iH
  have ab : geometric F=A*B := by
    rw [factor]
    change H*T=C c⁻¹*H*(C c*T)
    calc
      H*T = C ((c⁻¹)*c)*(H*T) := by rw [inv_mul_cancel₀ hm,map_one,one_mul]
      _ = _ := by rw [map_mul]; ring
  have ao : eval y A=0 := by simp [A,hon]
  have bo : eval y B≠0 := by simpa only [B,map_mul,eval_C] using mul_ne_zero hm tof
  have ac : A.coeff m=1 := by simp only [A,coeff_C_mul,c,inv_mul_cancel₀ hm]
  obtain ⟨af,bf⟩ := normalizedFactor_fixed F p A B ia ab ao bo ac
  obtain ⟨q,_⟩ := ExpChar.exists k
  obtain ⟨r,A₀,a0⟩ := fixedPolynomial_frobeniusDescent q A af
  obtain ⟨s,B₀,b0⟩ := fixedPolynomial_frobeniusDescent q B bf
  let e := q^(r+s)
  have er : (q^r)*(q^s)=e := (pow_add ..).symm
  have es : (q^s)*(q^r)=e := (mul_comm ..).trans er
  have mA : geometric (A₀^(q^s)) = A^e := by change (map φ) _ = _; rw [map_pow,show map φ A₀=A^q^r from a0,←pow_mul,er]
  have mB : geometric (B₀^(q^r)) = B^e := by change (map φ) _ = _; rw [map_pow,show map φ B₀=B^q^s from b0,←pow_mul,es]
  have ground : F^e = A₀^(q^s) * B₀^(q^r) := by
    apply map_injective φ φ.injective
    rw [map_pow,map_mul,show map φ F=A*B from ab,show map φ (A₀^q^s)=A^e from mA,
      show map φ (B₀^q^r)=B^e from mB,mul_pow]
  have product : F ∣ A₀^(q^s) * B₀^(q^r) := ground ▸ dvd_pow_self F (expChar_pow_pos k q (r+s)).ne'
  have notB : ¬ F ∣ B₀^(q^r) := by
    rintro ⟨G,hG⟩
    have v := congrArg (fun g : Poly k (n+1) ↦ eval y (geometric g)) hG
    rw [mB,map_pow,evaluated (F*G),map_mul (eval p),on,zero_mul,map_zero] at v
    exact pow_ne_zero e bo v
  have div := map_dvd (map φ) ((irr.prime.dvd_or_dvd product).resolve_right notB)
  have sq := geometric_squarefree_of_irreducible_pderiv irr ⟨i,fun z ↦ smooth (by rw [z,map_zero])⟩
  have back := sq.isRadical e A (mA ▸ div)
  exact (associated_of_dvd_dvd (show A ∣ geometric F from ⟨B,ab⟩) back).irreducible_iff.mp ia

end DimensionGrowth
