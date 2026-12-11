/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.AuxiliaryEvaluationRank
import DimensionGrowth.Proofs.Algebra.Polynomials.MonomialDegreeSums
import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.JetHilbertCoefficients
import Mathlib.Tactic

/-! The sum of the affine degrees of a plane curve's standard
monomials. The factor one half is used in the integral-box exponent. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The affine two-variable footprint below t has total weight no
larger than δt(t+1)/2. The statement holds for arbitrary leading monomials. -/
theorem affinePlane_standardDegreeSum {δ t : ℕ} (a : Fin 2 →₀ ℕ) (degree : a.degree=δ)
    (two : 2≤δ) (ht : δ≤t) :
    let J := (jetExponents 2 (t+1)).filter (fun b ↦ ¬a≤b)
    ((∑ b∈J, b.degree : ℕ):ℝ)≤(δ:ℝ)*t*(t+1)/2 := by
  intro J
  let S := jetExponents 2 (t+1)
  let U := jetExponents 2 (t-δ+1)
  have multiples : S.filter (a≤·)=U.image (a+·) := by
    ext b
    simp only [S,U,Finset.mem_filter,Finset.mem_image,mem_jetExponents,Nat.lt_succ_iff]
    constructor
    · rintro ⟨hb,le⟩
      have back : a+(b-a)=b := add_tsub_cancel_of_le le
      have eq := congrArg Finsupp.degree back
      rw [map_add,degree] at eq
      exact ⟨b-a,by omega,back⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨by rw [map_add,degree]; omega,le_add_of_nonneg_right (bot_le : (0:Fin 2 →₀ ℕ)≤z)⟩
  have all (n : ℕ) : ∑ b∈jetExponents 2 (n+1), b.degree=2*(n+2).choose 3 := by
    simpa only [AffineTerms,Finset.sum_coe_sort] using affineTerms_degreeSum 2 n
  have cardU : U.card=(t-δ+2).choose 2 := by
    simpa only [U,AffineTerms,Fintype.card_coe] using card_affineTerms 2 (t-δ)
  have multiSum : (∑ b∈S.filter (a≤·), b.degree)=U.card*δ+2*(t-δ+2).choose 3 := by
    rw [multiples,Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
    simp only [map_add,degree,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,U,all]
  have both := Finset.sum_filter_add_sum_filter_not S (a≤·) Finsupp.degree
  change (∑ b∈S.filter (a≤·), b.degree)+(∑ b∈J, b.degree)=∑ b∈S, b.degree at both
  rw [multiSum,cardU,show (∑ b∈S, b.degree)=_ from all t] at both
  have val : ((∑ b∈J, b.degree:ℕ):ℝ)=jetBoxCoefficient 2 δ t := by
    have e := congrArg (Nat.cast (R:=ℝ)) both
    push_cast at e
    dsimp only [jetBoxCoefficient]
    push_cast
    linarith only [e]
  have δtwo : (2:ℝ)≤δ := by exact_mod_cast two
  rw [val,(curveJet_hilbertCoefficients δ t ht).1]
  exact sub_le_self _ (by positivity [show (0:ℝ)≤δ-1 by linarith,show (0:ℝ)≤δ-2 by linarith])

/-- A nonzero minor at the Hilbert rank may use columns with the
required affine degree sum, besides detecting a proper relation. -/
theorem affinePlaneEquation_or_weightedMinor {K ι : Type} [Field K] [Finite ι] {δ t : ℕ}
    (g : Poly K 2) (degree : g.totalDegree=δ) (two : 2≤δ) (ht : δ≤t) (x : ι → Vec K 2) :
    let m := (t+2).choose 2-(t-δ+2).choose 2
    (∃ G : Poly K 2, G.totalDegree≤t ∧ ¬geometric g∣geometric G ∧ ∀ i, eval (x i) G=0) ∨
    ∃ (rows : Fin m ↪ ι) (cols : Fin m → AffineTerms 2 t), rowMinor (affineEvaluationMatrix (x ∘ rows) t) cols≠0 ∧
      ((∑ j, (cols j).val.degree:ℕ):ℝ)≤(δ:ℝ)*t*(t+1)/2 := by
  intro m
  rcases affineEquation_or_standardMinor g degree ht x with rel | ⟨rows,cols,nz,inj,standard⟩
  · exact Or.inl rel
  let a := MonomialOrder.degLex.degree g
  let J := (jetExponents 2 (t+1)).filter (fun b ↦ ¬a≤b)
  let image := Finset.univ.image (fun j ↦ (cols j).val)
  have inc : image⊆J := by
    rintro b hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨(cols j).property,standard j⟩
  have weights : (∑ j, (cols j).val.degree)≤∑ b∈J, b.degree := by
    have e : (∑ b∈image, b.degree)=∑ j, (cols j).val.degree := Finset.sum_image (fun _ _ _ _ h ↦ inj h)
    exact e.symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ ↦ Nat.zero_le _))
  have da : a.degree=δ := (degree_degLexDegree (f:=g)).trans degree
  exact Or.inr ⟨rows,cols,nz,(Nat.cast_le.mpr weights).trans (affinePlane_standardDegreeSum a da two ht)⟩

end DimensionGrowth
