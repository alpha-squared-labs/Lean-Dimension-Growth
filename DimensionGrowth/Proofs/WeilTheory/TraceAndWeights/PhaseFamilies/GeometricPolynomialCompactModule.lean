/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricZeroDimensionalStalk

/-! A compact module for every constructible polynomial phase over the
geometric residue field, including phases which have no ground-field
polynomial representative. The same module computes the rank for any
choice of the unspecified étale operations. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
open scoped ZeroObject
namespace DimensionGrowth
open FourierConstructibleCurve EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n p : ℕ}
variable (S : Set (Vec (Alg k) n)) (P : Poly (Alg k) n) (cx : ∃ b, complexity S b)

def polynomialOpenModel (pt : S.Nonempty) (low : affineDim S ≤ 1) :
    OpenPhaseModel S (fun x ↦ eval x P) where
  inhabitedDomain := pt
  locus := domainOpen S cx low
  membership := affinePoint_mem S cx low
  phase := Ideal.Quotient.mk _ P
  evaluation_eq := fun _ _ ↦ rfl

def polynomialConstructibleModel (pt : S.Nonempty) :
    ConstructiblePhaseModel (k := k) S (fun x ↦ eval x P) where
  inhabitedDomain := pt
  locus := fourierSchemeDomain S cx.choose_spec
  constructible := fourierSchemeDomain_constructible S cx.choose_spec
  membership := affinePoint_mem_fourierSchemeDomain S cx.choose_spec
  phase := Ideal.Quotient.mk _ P
  evaluation_eq := fun _ _ ↦ rfl

def geometricPolynomialCompactModule (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (i : ℕ) : ModuleCat.{0} Coeff := by
  classical
  exact if pt : S.Nonempty then
    if low : affineDim S ≤ 1 then (polynomialOpenModel S P cx pt low).compactModule ι ψ i
    else (polynomialConstructibleModel S P cx pt).compactModule odd ι ψ i
  else 0

/-- A polynomial phase with a specified geometric unit function in the
same source coordinates, including its values outside the cut. -/
def geometricPolynomialPhaseWithUnit (u : Vec (Alg k) n → Alg k) : Phase k 0 n :=
  { geometricPolynomialPhase S P with unit := fun _ ↦ u }

theorem geometricRanks_polynomial_of_unit_one (u : Vec (Alg k) n → Alg k) (one : ∀ x ∈ S, u x = 1)
    (E : EtaleData) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (i : ℕ) :
    (E.withGeometricRanks ι).rank (geometricPolynomialPhaseWithUnit S P u) ψ 0 i =
      finrank Coeff (geometricPolynomialCompactModule S P cx odd ι ψ i) := by
  classical
  let A := geometricPolynomialPhaseWithUnit (k := k) S P u
  by_cases pt : S.Nonempty
  · by_cases low : affineDim S ≤ 1
    · have eq : geometricPolynomialCompactModule S P cx odd ι ψ i =
          (polynomialOpenModel S P cx pt low).compactModule ι ψ i := by simp [geometricPolynomialCompactModule,pt,low]
      rw [eq]
      exact (geometricRanks_low E ι A ψ 0 i low).trans
        (geometricOpenRanks_eq E ι A ψ 0 i one (polynomialOpenModel S P cx pt low))
    · have eq : geometricPolynomialCompactModule S P cx odd ι ψ i =
          (polynomialConstructibleModel S P cx pt).compactModule odd ι ψ i := by simp [geometricPolynomialCompactModule,pt,low]
      rw [eq]
      exact geometricRanks_constructible E ι A ψ 0 i odd (lt_of_not_ge low) one
        (polynomialConstructibleModel S P cx pt)
  · have empty := Set.not_nonempty_iff_eq_empty.mp pt
    have small : affineDim S ≤ 1 := by rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
    have rank := (geometricRanks_low E ι A ψ 0 i small).trans (geometricOpenRanks_empty E ι A ψ 0 i empty)
    have eq : geometricPolynomialCompactModule S P cx odd ι ψ i = 0 := by simp [geometricPolynomialCompactModule,pt]
    rw [eq]
    have := ModuleCat.isZero_iff_subsingleton.mp (isZero_zero (ModuleCat.{0} Coeff))
    exact rank.trans finrank_zero_of_subsingleton.symm

theorem geometricRanks_polynomial (E : EtaleData) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (i : ℕ) :
    (E.withGeometricRanks ι).rank (geometricPolynomialPhase S P) ψ 0 i =
      finrank Coeff (geometricPolynomialCompactModule S P cx odd ι ψ i) :=
  geometricRanks_polynomial_of_unit_one S P cx (fun _ ↦ 1) (fun _ _ ↦ rfl) E odd ι ψ i

omit [Fintype k] in
/-- The unique zero-parameter fibre of a bounded phase is constructible in
its original source coordinates. -/
theorem Phase.nullaryDomain_complexity {A : Phase k 0 n} {b : ℕ} (size : A.bounded b) :
    complexity (A.domain 0) b := by
  have fibre := size.1.fibre (0 : Vec (Alg k) 0)
  convert fibre using 1
  ext z
  have par : (fun j : Fin 0 ↦ Fin.append (0 : Vec (Alg k) 0) z (j.castAdd n)) = 0 :=
    funext fun i ↦ i.elim0
  change z ∈ A.domain 0 ↔ (fun i ↦ Fin.append (0 : Vec (Alg k) 0) z (i.natAdd 0)) ∈ A.domain _
  simp only [Fin.append_right,par]

omit [Fintype k] in
theorem Phase.nullaryDomain_constructible {A : Phase k 0 n} {b : ℕ} (size : A.bounded b) :
    ∃ c, complexity (A.domain 0) c := ⟨b,Phase.nullaryDomain_complexity size⟩

end DimensionGrowth
