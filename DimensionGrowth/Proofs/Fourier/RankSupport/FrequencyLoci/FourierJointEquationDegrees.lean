/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization

/-! A bounded polynomial in the joint parameter and fibre coordinates
has a uniform nested polynomial presentation over any coefficient field. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def jointAsFibre (R : Type) [CommRing R] (p n : ℕ) : Poly R (p+n) →+* Poly (Poly R p) n :=
  eval₂Hom ((C : Poly R p →+* Poly (Poly R p) n).comp C) (Fin.append (fun i ↦ C (X i)) X)

theorem jointAsFibre_eval {K : Type} [Field K] {p n : ℕ} (P : Poly K (p+n)) (z : Vec K p) (x : Vec K n) :
    eval x (MvPolynomial.map (eval z) (jointAsFibre K p n P)) = eval (Fin.append z x) P := by
  let f := ((eval x).comp (MvPolynomial.map (eval z))).comp (jointAsFibre K p n)
  have eq : f = eval (Fin.append z x) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f,jointAsFibre]
    · intro i
      cases i using Fin.addCases with
      | left i => simp [f,jointAsFibre]
      | right i => simp [f,jointAsFibre,-Fin.natAdd_eq_addNat]
  exact DFunLike.congr_fun eq P

private theorem mapDegree {R K : Type} [CommRing R] [CommRing K] {n : ℕ} (φ : R →+* K) (P : Poly R n) :
    (MvPolynomial.map φ P).totalDegree ≤ P.totalDegree := by
  classical exact Finset.sup_mono (support_map_subset φ P)

private theorem jointAsFibre_map {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)
    {p n : ℕ} (P : Poly R (p+n)) : MvPolynomial.map (MvPolynomial.map φ) (jointAsFibre R p n P) =
      jointAsFibre K p n (MvPolynomial.map φ P) := by
  let f := (MvPolynomial.map (MvPolynomial.map φ)).comp (jointAsFibre R p n)
  let g := (jointAsFibre K p n).comp (MvPolynomial.map φ)
  have eq : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [f,g,jointAsFibre]
    · intro i
      cases i using Fin.addCases with
      | left i => simp [f,g,jointAsFibre]
      | right i => simp [f,g,jointAsFibre,-Fin.natAdd_eq_addNat]
  exact DFunLike.congr_fun eq P

/-- The bound for both degrees of the nested polynomial is chosen over the
integers, before the coefficient ring or the coefficients are specified. -/
theorem jointAsFibre_degreeBudget (p n d : ℕ) : ∃ c,∀ (K : Type) [CommRing K] (P : Poly K (p+n)),
    P.totalDegree ≤ d → (jointAsFibre K p n P).totalDegree ≤ c ∧
      ∀ a,((jointAsFibre K p n P).coeff a).totalDegree ≤ c := by
  classical
  let R := MvPolynomial (AffineTerms (p+n) d) ℤ
  let V : Poly R (p+n) := affineFromCoefficients (fun i : AffineTerms (p+n) d ↦ X i)
  let U := jointAsFibre R p n V
  let c := U.totalDegree + U.support.sup (fun a ↦ (U.coeff a).totalDegree)
  refine ⟨c,fun K _ P deg ↦ ?_⟩
  let φ : R →+* K := eval₂Hom (Int.castRingHom K) (fun i ↦ P.coeff i.val)
  have recovers : MvPolynomial.map φ V = P := by
    dsimp only [V]
    rw [map_affineFromCoefficients]
    refine Eq.trans (congrArg (affineFromCoefficients (n:=p+n) (e:=d)) (funext fun e ↦ ?_)) (affineFromCoefficients_recover P deg)
    exact eval₂Hom_X' (Int.castRingHom K) (fun i : AffineTerms (p+n) d ↦ P.coeff i.val) e
  have specialized := jointAsFibre_map φ V (p:=p) (n:=n)
  rw [recovers] at specialized
  change MvPolynomial.map (MvPolynomial.map φ) U = _ at specialized
  rw [←specialized]
  refine ⟨(mapDegree ..).trans (Nat.le_add_right ..),fun a ↦ ?_⟩
  rw [coeff_map]
  apply (mapDegree ..).trans
  by_cases ha : a ∈ U.support
  · exact (Finset.le_sup (f:=fun a ↦ (U.coeff a).totalDegree) ha).trans (Nat.le_add_left ..)
  · simp [notMem_support_iff.mp ha]

end DimensionGrowth.Fourier
