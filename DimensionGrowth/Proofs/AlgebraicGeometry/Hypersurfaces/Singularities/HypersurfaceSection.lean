/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.ComponentDegrees
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Cutting an integral projective scheme by a form outside its prime
ideal. The Hilbert polynomial includes all scheme-theoretic multiplicities. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- Multiplication by a surviving degree-r form and restriction to its
zero scheme give an exact sequence on each actual homogeneous piece. -/
theorem section_hilbertFunction {k : Type*} [Field k] {n r : ℕ}
    (I : Ideal (Poly k n)) (hI : IsProjectiveIdeal I) {F : Poly k n}
    (hf : F.IsHomogeneous r) (hn : F ∉ I) (t : ℕ) :
    hilbertFunction (I ⊔ Ideal.span {F}) (t+r) + hilbertFunction I t = hilbertFunction I (t+r) := by
  let : I.IsPrime := hI.2.1
  let J := I ⊔ Ideal.span {F}
  let q := Ideal.Quotient.mkₐ k I
  let p := Ideal.Quotient.mkₐ k J
  let H := homogeneousSubmodule (Fin n) k
  let U (i : ℕ) := (H i).map q.toLinearMap
  let V := (H (t+r)).map p.toLinearMap
  let μ : U t →ₗ[k] U (t+r) := ((LinearMap.mulRight k (q F)).comp (U t).subtype).codRestrict _ fun x ↦ by
    obtain ⟨a,ha,eq⟩ := x.property
    refine ⟨a*F,IsHomogeneous.mul ha hf,?_⟩
    exact (map_mul q a F).trans (congrArg (· * q F) eq)
  have nz : q F ≠ 0 := fun h ↦ hn (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have inj : Function.Injective μ := fun x y eq ↦ Subtype.ext (mul_right_cancel₀ nz (congrArg Subtype.val eq))
  let f := Ideal.Quotient.factorₐ k (show I ≤ J from le_sup_left)
  let π : U (t+r) →ₗ[k] V := (f.toLinearMap.comp (U (t+r)).subtype).codRestrict V fun x ↦ by
    obtain ⟨a,ha,eq⟩ := x.property
    exact ⟨a,ha,congrArg f eq⟩
  have surj : Function.Surjective π := by
    rintro ⟨_,a,ha,rfl⟩
    exact ⟨⟨q a,a,ha,rfl⟩,rfl⟩
  have exactness : LinearMap.ker π = LinearMap.range μ := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,eq⟩ := x.property
      have vanish : p a = 0 := (congrArg f eq).trans (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
      obtain ⟨b,hb,c,hc,bc⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp vanish)
      obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hc
      have he := congrArg (homogeneousComponent (t+r)) (hv ▸ bc : b+F*v=a)
      rw [map_add, mul_comm F v, component_mul_form hf, ite_eq_left (Nat.le_add_left r t),
        Nat.add_sub_cancel, homogeneousComponent_eq_self ha] at he
      let u : U t := ⟨q (homogeneousComponent t v),_,homogeneousComponent_mem _ _,rfl⟩
      refine ⟨u,Subtype.ext ?_⟩
      change q (homogeneousComponent t v) * q F = x.val
      change q a = x.val at eq
      rw [← map_mul, ← eq, ← he, map_add,
        show q (homogeneousComponent (t+r) b) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (hI.1 b hb _),zero_add]
    · rintro ⟨u,rfl⟩
      have hF : p F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        ((show Ideal.span {F} ≤ J from le_sup_right) (Ideal.mem_span_singleton_self F))
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change f (u.val * q F) = 0
      rw [map_mul, show f (q F) = 0 from hF, mul_zero]
  have h := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, exactness, LinearMap.finrank_range_of_inj inj] at h
  exact h

private theorem hilbert_difference_coeff {d r : ℕ} (P : Polynomial ℚ) (hd : P.natDegree = d+1) :
    (P - Polynomial.taylor (-(r:ℚ)) P).coeff d = (d+1 : ℚ) * r * P.leadingCoeff := by
  open Polynomial in
  have h : (hasseDeriv d P).natDegree ≤ 1 := (natDegree_hasseDeriv_le ..).trans (by rw [hd]; omega)
  rw [Polynomial.coeff_sub, Polynomial.taylor_coeff,
    Polynomial.eval_eq_sum_range' (h.trans_lt (by decide) : _ < 2)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one,
    pow_one, Polynomial.hasseDeriv_coeff, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.add_comm 1 d, show P.coeff (d+1) = P.leadingCoeff by rw [← hd,Polynomial.coeff_natDegree],
    Nat.choose_succ_self_right, Nat.cast_add]
  ring

/-- A degree-r hypersurface that cuts a positive-dimensional integral
projective scheme properly has scheme degree rδ and projective dimension d
when its input has dimension d+1. -/
theorem section_dimDegree {k : Type*} [Field k] {n d δ r : ℕ} (I : Ideal (Poly k n))
    (hI : IsProjectiveIdeal I) (degree : DimDegree I (d+1) δ) {F : Poly k n}
    (hf : F.IsHomogeneous r) (hn : F ∉ I) (hr : 0 < r) :
    DimDegree (I ⊔ Ideal.span {F}) d (r*δ) := by
  obtain ⟨P,hP,hd,lc,T,hT⟩ := degree
  let Q := P - Polynomial.taylor (-(r:ℚ)) P
  have eq := hilbert_difference_coeff (r := r) P hd
  have nc : Q.coeff d ≠ 0 := by
    rw [show Q.coeff d = _ from eq]
    exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have upper : Q.natDegree ≤ d := by
    have le : Q.natDegree ≤ d+1 := (Polynomial.natDegree_sub_le ..).trans (by simp [hd])
    have zero : Q.coeff (d+1) = 0 := by
      simp only [Q, ← hd, Polynomial.coeff_sub, Polynomial.coeff_taylor_natDegree, Polynomial.coeff_natDegree,
        sub_self]
    by_contra! h
    have de : Q.natDegree = d+1 := by omega
    exact (Polynomial.leadingCoeff_ne_zero.mpr (show Q ≠ 0 from fun hz ↦ nc (hz ▸ Polynomial.coeff_zero _)))
      (by rw [Polynomial.leadingCoeff,de,zero])
  have dQ := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero upper nc
  refine ⟨Q,fun hz ↦ nc (hz ▸ Polynomial.coeff_zero _),dQ,?_,T+r,fun t ht ↦ ?_⟩
  · rw [Polynomial.leadingCoeff,dQ,eq, Nat.cast_mul, ← lc,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    ring
  · have htr : t-r+r = t := by omega
    have he := section_hilbertFunction I hI hf hn (t-r)
    rw [htr] at he
    change (P - Polynomial.taylor (-(r:ℚ)) P).eval (t:ℚ) = _
    rw [Polynomial.eval_sub, Polynomial.taylor_eval, ← sub_eq_add_neg, ← Nat.cast_sub (by omega : r ≤ t),
      hT t (by omega),hT (t-r) (by omega)]
    exact sub_eq_of_eq_add (by exact_mod_cast he.symm)

/-- The total degree of any finite set of distinct projective components
of the expected dimension is bounded by rδ, including in a nonreduced section. -/
theorem section_componentDegree_bound {k ι : Type*} [Field k] [Fintype ι] {n d δ r : ℕ}
    (I : Ideal (Poly k n)) (hI : IsProjectiveIdeal I) (degree : DimDegree I (d+1) δ)
    {F : Poly k n} (hf : F.IsHomogeneous r) (hn : F ∉ I) (hr : 0 < r)
    (P : ι → Ideal (Poly k n)) (below : ∀ i, I ⊔ Ideal.span {F} ≤ P i)
    (hP : ∀ i, IsProjectiveIdeal (P i)) (incomp : ∀ i j, i ≠ j → ¬ P i ≤ P j)
    (e : ι → ℕ) (he : ∀ i, DimDegree (P i) d (e i)) : ∑ i, e i ≤ r*δ :=
  componentDegree_sum_le _ (section_dimDegree I hI degree hf hn hr) P below hP incomp e he

end DimensionGrowth
