/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The homogeneous product identity below adapts the Tau Ceti contributors'
RingTheory.MvPolynomial.Homogeneous (2026, Apache 2.0).
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.GradedAlgebra.Basic

/-! Passage from a homogeneous equation to the projective variety estimates
uses the same Hilbert function and the same point heights on both sides. -/

public noncomputable section
namespace DimensionGrowth
open MvPolynomial Module

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem component_mul_form {k : Type*} [Field k] {n δ : ℕ} {F : Poly k n}
    (hF : F.IsHomogeneous δ) (a : Poly k n) (t : ℕ) :
    homogeneousComponent t (a * F) =
      if δ ≤ t then homogeneousComponent (t-δ) a * F else 0 := by
  have proj (g : Poly k n) (i : ℕ) :
      (DirectSum.decompose (homogeneousSubmodule (Fin n) k) g i : Poly k n) =
        homogeneousComponent i g := decomposition.decompose'_apply g i
  simpa only [proj] using DirectSum.coe_decompose_mul_of_right_mem
    (homogeneousSubmodule (Fin n) k) t (a := a) ((mem_homogeneousSubmodule δ F).mpr hF)

theorem projectiveIdeal_of_irreducibleForm {k : Type*} [Field k] {N δ : ℕ} {F : Poly k (N+1)}
    (hom : F.IsHomogeneous δ) (hi : Irreducible F) (hδ : 2 ≤ δ) : IsProjectiveIdeal (Ideal.span {F}) := by
  refine ⟨?_, (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime, 0, ?_⟩
  · intro g hg t
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hg
    rw [mul_comm, component_mul_form hom]
    split
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    · exact Ideal.zero_mem _
  · intro hx
    have hle := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp hx) (X_ne_zero _)
    rw [hom.totalDegree hi.ne_zero, totalDegree_X] at hle
    omega

theorem projectiveIdeal_of_form {k : Type*} [Field k] {N δ : ℕ} {F : Poly k (N+1)}
    (hf : geoForm δ F) (hδ : 2 ≤ δ) : IsProjectiveIdeal (Ideal.span {F}) :=
  projectiveIdeal_of_irreducibleForm hf.1 hf.irreducible hδ

theorem idealPoints_span_form {k : Type*} [Field k] {n : ℕ} (F : Poly k n) :
    idealPoints (Ideal.span {F}) = hypersurface F := by
  ext x
  change x.rep ∈ zeroLocus k (Ideal.span {F}) ↔ eval x.rep F = 0
  rw [zeroLocus_span]
  change (∀ p ∈ ({F} : Set _), eval x.rep p = 0) ↔ _
  simp

/-- Rank-nullity for multiplication by the equation between homogeneous
pieces, valid in arbitrary characteristic and for reducible forms. -/
theorem hypersurface_hilbertFunction {k : Type*} [Field k] {N δ : ℕ} {F : Poly k (N+1)}
    (hf : F.IsHomogeneous δ) (hne : F ≠ 0) (t : ℕ) (ht : δ ≤ t) :
    hilbertFunction (Ideal.span {F}) t + (t-δ+N).choose N = (t+N).choose N := by
  let H := homogeneousSubmodule (Fin (N+1)) k
  let I := Ideal.span {F}
  let π := (Ideal.Quotient.mkₐ k I).toLinearMap.comp (H t).subtype
  let μ : H (t-δ) →ₗ[k] H t :=
    (((LinearMap.mulRight k F).comp (H (t-δ)).subtype).codRestrict (H t) fun p ↦ by
      change (p.val * F).IsHomogeneous t
      simpa only [Nat.sub_add_cancel ht] using IsHomogeneous.mul p.property hf)
  have hinj : Function.Injective μ := fun a b h ↦ Subtype.ext (mul_right_cancel₀ hne
    (congrArg Subtype.val h))
  have hk : LinearMap.ker π = LinearMap.range μ := by
    ext p
    constructor
    · intro hp
      have hm := Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk I p.val = 0 from hp)
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hm
      have he := congrArg (homogeneousComponent t) (ha.trans (mul_comm F a))
      rw [homogeneousComponent_eq_self p.property, component_mul_form hf, ite_eq_left ht] at he
      exact ⟨⟨_, homogeneousComponent_mem _ a⟩, Subtype.ext he.symm⟩
    · rintro ⟨a, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _)))
  have hdim (j : ℕ) : finrank k (H j) = (j+N).choose N := by
    simp only [H, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
      Nat.multichoose_eq, show N+1+j-1 = j+N by omega, Nat.choose_symm_add]
  have hr := π.finrank_range_add_finrank_ker
  rw [hk, LinearMap.finrank_range_of_inj hinj, hdim, hdim] at hr
  have hrange : LinearMap.range π = (H t).map (Ideal.Quotient.mkₐ k I).toLinearMap := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩
  rwa [hrange] at hr

private theorem choose_telescoping (d t r : ℕ) (h : r ≤ t) :
    (t-r+(d+1)).choose (d+1) + (∑ i ∈ Finset.range r, (t+d-i).choose d) =
      (t+(d+1)).choose (d+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← ih (by omega), Finset.sum_range_succ,
      show t-r+(d+1) = (t+d-r)+1 by omega, Nat.choose_succ_succ,
      show t-(r+1)+(d+1) = t+d-r by omega]
    ac_rfl

theorem hypersurface_hilbertFunction_sum {k : Type*} [Field k] {d δ : ℕ} {F : Poly k (d+2)}
    (hf : F.IsHomogeneous δ) (hne : F ≠ 0) (t : ℕ) (ht : δ ≤ t) :
    hilbertFunction (Ideal.span {F}) t = ∑ i ∈ Finset.range δ, (t+d-i).choose d := by
  have he := hypersurface_hilbertFunction hf hne t ht
  have hcomb := choose_telescoping d t δ ht
  omega

/-- The Hilbert polynomial of a degree-δ hypersurface in projective
(d+1)-space is the sum of δ translates of the ambient d-space polynomial. -/
theorem hypersurface_dimDegree {k : Type*} [Field k] {d δ : ℕ} {F : Poly k (d+2)}
    (hf : F.IsHomogeneous δ) (hne : F ≠ 0) (hδ : 0 < δ) :
    DimDegree (Ideal.span {F}) d δ := by
  let P := ∑ i ∈ Finset.range δ, Polynomial.preHilbertPoly ℚ d i
  have hcoef : P.coeff d = (δ:ℚ)*(d.factorial:ℚ)⁻¹ := by
    simp [P, Polynomial.coeff_preHilbertPoly_self]
  have hc : P.coeff d ≠ 0 := hcoef ▸ (by positivity)
  have hdeg : P.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_preHilbertPoly ℚ d i).le) hc
  refine ⟨P, fun hz ↦ hc (hz ▸ Polynomial.coeff_zero _), hdeg, ?_, δ, ?_⟩
  · rw [Polynomial.leadingCoeff, hdeg, hcoef, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  · intro t ht
    change (Polynomial.eval (t:ℚ) P) = _
    simp only [P, Polynomial.eval_finsetSum]
    rw [hypersurface_hilbertFunction_sum hf hne t ht, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i hi ↦ Polynomial.preHilbertPoly_eq_choose_add_sub ℚ d
      (by have := Finset.mem_range.mp hi; omega)

/-- Apply a variety bound to the actual polynomial hypersurface, at the
original height and with its original number of homogeneous coordinates. -/
theorem cubicEstimate_of_variety {K : Type} [Field K] [NumberField K] {d : ℕ} {ε : ℝ}
    (h : varietyEstimate K (d+1) 3 (· = d) ε) :
    cubicEstimate K (d+2) (fun _ _ ↦ True) ε := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun F hf B hB _ ↦ ?_⟩
  have hc := h _ d (projectiveIdeal_of_form hf (by decide))
    (hypersurface_dimDegree hf.1 hf.irreducible.ne_zero (by decide)) rfl B hB
  rw [idealPoints_span_form] at hc
  simpa only [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right] using hc

theorem nineEffective_of_cases : Inference.nineEffective := by
  intro quad seven prior K _ _ n
  refine ⟨quad K n, ?_⟩
  by_cases hn : n = 9
  · subst n
    have all : withEpsilon K (7+2) (fun _ _ ↦ True) :=
      fun ε hε ↦ cubicEstimate_of_variety (seven K (7+1) ε hε)
    exact all.monoFamily (fun _ _ _ _ ↦ trivial)
  apply ((quad K n).union (prior K n)).monoFamily
  intro F _ _ hs
  have hv := effective_le_variables F
  have hn' : 10 ≤ n := by omega
  by_cases hc : singularCodim F 3
  · by_cases hq : quadricSpan F
    · exact Or.inl ⟨hs, hc, hq⟩
    · right; exact ⟨hn', hs.ge, by tauto⟩
  · exact Or.inr ⟨hn', hs.ge, Or.inl hc⟩

end DimensionGrowth
