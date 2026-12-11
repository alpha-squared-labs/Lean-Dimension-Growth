/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralPatternParameters
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierPrincipalOpenLissityWitness

/-! Mutually exclusive integral coefficient cells for an invertible marked
coordinate in a Boolean format. Each inverse-coordinate algebra and its
rank-two quadratic cover are defined before the residue characteristic. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Fourier
open KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def principalEquationPolynomial {R : Type} [CommRing R] {m : ℕ} (I : Ideal (Poly R m)) (h : Poly R m) :
    Poly R m →+* principalEquationRing I h :=
  (algebraMap (Poly R m ⧸ I) (principalEquationRing I h)).comp (Ideal.Quotient.mk I)

theorem principalEquationPolynomial_denominator {R : Type} [CommRing R] {m : ℕ} (I : Ideal (Poly R m)) (h : Poly R m) :
    IsUnit (principalEquationPolynomial I h h) :=
  IsLocalization.Away.algebraMap_isUnit (S:=principalEquationRing I h) (Ideal.Quotient.mk I h)

theorem principalEquationEvaluation_polynomial {R K : Type} [CommRing R] [Field K] {m : ℕ} (I : Ideal (Poly R m)) (h : Poly R m)
    (φ : R →+* K) (x : principalEquationPoints I h φ) (f : Poly R m) :
    principalEquationEvaluation I h φ x (principalEquationPolynomial I h f) = eval₂ φ x.val f :=
  IsLocalization.Away.lift_eq (S:=principalEquationRing I h) (g:=Ideal.Quotient.lift I (eval₂Hom φ x.val) x.property.1)
    (Ideal.Quotient.mk I h) (isUnit_iff_ne_zero.mpr x.property.2) (Ideal.Quotient.mk I f)

variable {b : ℕ} (s : IntegralPatternFormat b) (m : ℕ) (a : Finset (Fin s.1.val))

def integralSignedCellIdeal : Ideal (Poly (IntegralPatternRing m b s) m) :=
  Ideal.span (Set.range (fun i : a ↦ integralPatternTest s m i.val))

def integralSignedCellDenominator (j : Fin m) : Poly (IntegralPatternRing m b s) m :=
  2 * X j * ∏ i ∈ aᶜ, integralPatternTest s m i

abbrev integralSignedCellRing (j : Fin m) :=
  principalEquationRing (integralSignedCellIdeal s m a) (integralSignedCellDenominator s m a j)

local notation "J" => integralSignedCellIdeal s m a
local notation "D" j:arg => integralSignedCellDenominator s m a j
local notation "T" j:arg => integralSignedCellRing s m a j
local notation "q" j:arg => principalEquationPolynomial (J) (D j)

def integralSignedCellCoordinate (j t : Fin m) : integralSignedCellRing s m a j := (q j) (X t)

/-- The marked coordinate and two are units on the same chart already
over the integer coefficient space. -/
theorem integralSignedCell_units (j : Fin m) : IsUnit (2 : T j) ∧ IsUnit (integralSignedCellCoordinate s m a j j) := by
  have h := principalEquationPolynomial_denominator (J) (D j)
  change IsUnit ((q j) (2 * X j * _)) at h
  rw [map_mul,map_mul,map_ofNat] at h
  have pair := isUnit_of_mul_isUnit_left h
  exact ⟨isUnit_of_mul_isUnit_left pair,isUnit_of_mul_isUnit_right pair⟩

/-- The fibre over any field is precisely this zero mask, with the
declared coordinate and two nonzero. No disjointness is lost if tests
coincide or become zero on specialization. -/
theorem integralSignedCell_points {K : Type} [Field K] (j : Fin m)
    (φ : IntegralPatternRing m b s →+* K) (x : Vec K m) :
    x ∈ principalEquationPoints (J) (D j) φ ↔
      (2 : K) ≠ 0 ∧ x j ≠ 0 ∧ Finset.univ.filter (fun i ↦ eval₂ φ x (integralPatternTest s m i)=0) = a := by
  let e := eval₂Hom φ x
  let F (i : Fin s.1.val) := e (integralPatternTest s m i)
  have rows : (∀ h ∈ (J), e h = 0) ↔ ∀ i ∈ a,F i = 0 := by
    constructor
    · intro all i hi
      exact all _ (Ideal.subset_span ⟨⟨i,hi⟩,rfl⟩)
    · intro all
      change (J) ≤ RingHom.ker e
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact all i.val i.property
  have den : e (D j) = 2 * x j * ∏ i ∈ aᶜ,F i := by
    simp only [integralSignedCellDenominator,map_mul,map_ofNat,map_prod]
    rw [show e (X j) = x j from eval₂_X ..]
  change ((∀ h ∈ (J), e h=0) ∧ e (D j) ≠ 0) ↔ (2 : K) ≠ 0 ∧ x j ≠ 0 ∧ Finset.univ.filter (fun i ↦ F i=0) = a
  rw [rows,den,mul_ne_zero_iff,mul_ne_zero_iff,Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨zeros,⟨two,weight⟩,rest⟩
    refine ⟨two,weight,Finset.ext (fun i ↦ ?_)⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun zero ↦ by_contra (fun off ↦ rest i (Finset.mem_compl.mpr off) zero),zeros i⟩
  · rintro ⟨two,weight,mask⟩
    have eq (i) : F i = 0 ↔ i ∈ a := by simp only [←mask,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun i hi ↦ (eq i).mpr hi,⟨two,weight⟩,fun i hi ↦ mt (eq i).mp (Finset.mem_compl.mp hi)⟩

/-- Evaluation through the inverse graph retains every original parameter,
source and function coordinate. -/
theorem integralSignedCell_evaluation {K : Type} [Field K] (j t : Fin m)
    (φ : IntegralPatternRing m b s →+* K) (x : principalEquationPoints (J) (D j) φ) :
    principalEquationEvaluation (J) (D j) φ x (integralSignedCellCoordinate s m a j t) = x.val t := by
  exact (principalEquationEvaluation_polynomial (J) (D j) φ x (X t)).trans (eval₂_X ..)

/-- The integral coefficient cell is nonempty, including masks with many
zero tests. Independent universal constants realize it over the rationals. -/
theorem integralSignedCell_nontrivial (j : Fin m) : Nontrivial (T j) := by
  let F (i : Fin s.1.val) : Poly ℚ m := if i ∈ a then 0 else 1
  have deg (i) : (F i).totalDegree ≤ b := by by_cases hi : i ∈ a <;> simp [F,hi]
  let φ := Marmon.specializeCoefficients F (b:=b)
  let x : Vec ℚ m := fun _ ↦ 1
  have pt : x ∈ principalEquationPoints (J) (D j) φ := by
    apply (integralSignedCell_points s m a j φ x).mpr
    refine ⟨by norm_num,one_ne_zero,Finset.ext (fun i ↦ ?_)⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,eval₂_eq_eval_map]
    rw [show map φ (integralPatternTest s m i) = F i from integralPatternTest_specialize s F deg i]
    by_cases hi : i ∈ a <;> simp [F,hi]
  exact (principalEquationEvaluation (J) (D j) φ ⟨x,pt⟩).domain_nontrivial

/-- The same finite étale quadratic cover of rank two specializes on every
odd-characteristic cell. Its defining sign function is the marked
coordinate from the given format. -/
theorem integralSignedCell_quadraticCover (j : Fin m) :
    Algebra.Etale (T j) (Cover (integralSignedCellCoordinate s m a j j)) ∧
      Nonempty (Module.Basis (Fin 2) (T j) (Cover (integralSignedCellCoordinate s m a j j))) := by
  let := integralSignedCell_nontrivial s m a j
  obtain ⟨two,unit⟩ := integralSignedCell_units s m a j
  exact cover_finiteEtale _ unit two

end DimensionGrowth.Fourier
