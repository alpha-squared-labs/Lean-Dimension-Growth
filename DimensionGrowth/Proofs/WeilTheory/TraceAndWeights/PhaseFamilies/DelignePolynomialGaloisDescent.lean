/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.ParameterDescent
public import DimensionGrowth.FiniteField
import Mathlib.FieldTheory.Galois.Infinite

/-! A Galois-equivariant polynomial function on a stable geometric
locus has a polynomial representative over the specified ground field. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
variable {E K : Type} [Field E] [Field K] [Algebra E K] [IsGalois E K] {n : ℕ}
    (S : Set (Vec K n)) (v : Vec K n → K)
local notation "Γ" => K ≃ₐ[E] K
local notation "rep" P:arg => ∀ x ∈ S, eval x P = v x
local notation "act" σ:arg x:arg => extendVec (n := n) (AlgEquiv.toRingEquiv σ).toRingHom x

omit [IsGalois E K] in
private theorem conjugate_represents (stable : ∀ (σ : Γ) x, x ∈ S → act σ x ∈ S)
    (values : ∀ (σ : Γ) x, x ∈ S → v (act σ x) = σ (v x))
    {P : Poly K n} (h : rep P) (σ : Γ) : rep (MvPolynomial.map σ.toRingEquiv.toRingHom P) := by
  intro x hx
  let y := act σ.symm x
  have hy := stable σ.symm x hx
  have back : act σ y = x := funext fun i ↦ σ.apply_symm_apply (x i)
  rw [← back]
  exact (MvPolynomial.map_eval σ.toRingEquiv.toRingHom y P).symm.trans
    ((congrArg σ (h y hy)).trans (values σ y hy).symm)

/-- A representative with the fewest nonzero coefficients is fixed: subtract
a multiple of the difference with a conjugate to eliminate a monomial. -/
theorem equivariant_polynomial_descends (stable : ∀ (σ : Γ) x, x ∈ S → act σ x ∈ S)
    (values : ∀ (σ : Γ) x, x ∈ S → v (act σ x) = σ (v x))
    (exists_rep : ∃ P : Poly K n, rep P) :
    ∃ P : Poly E n, ∀ x ∈ S, eval₂Hom (algebraMap E K) x P = v x := by
  classical
  have ex : ∃ a : ℕ, ∃ P : Poly K n, (rep P) ∧ P.support.card = a :=
    exists_rep.elim fun p hp ↦ ⟨_,p,hp,rfl⟩
  obtain ⟨P,hP,minimal⟩ := Nat.find_spec ex
  have fixed (σ : Γ) : MvPolynomial.map σ.toRingEquiv.toRingHom P = P := by
    let Q := MvPolynomial.map σ.toRingEquiv.toRingHom P
    have hQ : rep Q := conjugate_represents S v stable values hP σ
    apply MvPolynomial.ext
    intro m
    by_contra diff
    have h : Q.coeff m - P.coeff m ≠ 0 := sub_ne_zero.mpr diff
    have hm : m ∈ P.support := mem_support_iff.mpr fun zero ↦ by
      apply diff
      simp [coeff_map,zero]
    let u := P.coeff m / (Q.coeff m - P.coeff m)
    let H := P - C u * (Q-P)
    have repH : rep H := fun x hx ↦ by simp [H,hQ x hx,hP x hx]
    have sub : H.support ⊆ P.support.erase m := by
      intro j hj
      apply Finset.mem_erase.mpr
      refine ⟨?_,?_⟩
      · rintro rfl
        apply (mem_support_iff.mp hj)
        simp only [H,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_C_mul,u]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ h).symm
      · by_contra absent
        have zero : P.coeff j = 0 := not_ne_iff.mp (fun nz ↦ absent (mem_support_iff.mpr nz))
        exact (mem_support_iff.mp hj) (by simp [H,Q,coeff_C_mul,coeff_map,zero])
    have lt := (Finset.card_le_card sub).trans_lt (Finset.card_erase_lt_of_mem hm)
    exact (Nat.not_lt_of_ge (Nat.find_min' ex ⟨H,repH,rfl⟩)) (lt.trans_eq minimal)
  have ground : P ∈ Set.range (MvPolynomial.map (σ := Fin n) (algebraMap E K)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hc
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    change σ.toRingEquiv.toRingHom (P.coeff m) = P.coeff m
    simpa only [coeff_map] using congrArg (fun q : Poly K n ↦ q.coeff m) (fixed σ)
  obtain ⟨Q,eq⟩ := ground
  exact ⟨Q,fun x hx ↦ (eval₂_eq_eval_map _ x Q).trans (eq ▸ hP x hx)⟩

/-- Descent of all equations defining a closed invariant locus. -/
theorem stable_closed_equations (stable : ∀ (σ : Γ) x, x ∈ S → act σ x ∈ S)
    (closed : zeroLocus K (vanishingIdeal K S) = S) :
    ∃ I : Ideal (Poly E n), ∀ y, y ∈ S ↔ ∀ f ∈ I, eval₂Hom (algebraMap E K) y f = 0 := by
  let J := vanishingIdeal K S
  have conj (σ : Γ) (p : Poly K n) (hp : p ∈ J) : MvPolynomial.map σ.toRingEquiv.toRingHom p ∈ J :=
    conjugate_represents S (fun _ ↦ 0) stable (by simp) hp σ
  have inv (σ : Γ) : J.map (MvPolynomial.map σ.toRingEquiv.toRingHom) = J := by
    apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun _ ↦ conj σ _))
    intro p hp
    let e := MvPolynomial.mapEquiv (Fin n) σ.toRingEquiv
    have h := Ideal.mem_map_of_mem e.toRingHom (conj σ.symm p hp)
    exact e.apply_symm_apply p ▸ h
  let I := J.comap (MvPolynomial.map (algebraMap E K))
  have full := galoisStableIdeal_descends E K J inv
  refine ⟨I,fun y ↦ ⟨fun hy f hf ↦ ?_, fun h ↦ ?_⟩⟩
  · exact (eval₂_eq_eval_map _ y f).trans (hf y hy)
  · rw [← closed]
    apply (show J ≤ RingHom.ker (eval y) from ?_)
    rw [← full,Ideal.map_le_iff_le_comap]
    exact fun f hf ↦ (eval₂_eq_eval_map _ y f).symm.trans (h f hf)

end DimensionGrowth.Deligne
