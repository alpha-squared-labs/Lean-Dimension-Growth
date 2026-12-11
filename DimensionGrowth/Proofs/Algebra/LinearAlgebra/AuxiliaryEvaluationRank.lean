/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.EvaluationMinorIdeals
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-! Extracting an auxiliary equation from a rank drop at the hypersurface
Hilbert rank. The polynomial vanishes on every row and stays independent
of the defining equation after passage to the algebraic closure. -/

public noncomputable section
open MvPolynomial MonomialOrder NumberField Matrix
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem affineStandard_card {n t : ℕ} (a : Fin n →₀ ℕ) (atMost : a.degree ≤ t) :
    ((jetExponents n (t+1)).filter fun d ↦ ¬ a ≤ d).card =
      (t+n).choose n - (t-a.degree+n).choose n := by
  let S := jetExponents n (t+1)
  let T := jetExponents n (t-a.degree+1)
  have multiples : S.filter (a ≤ ·) = T.image (a+·) := by
    ext d
    simp only [S,T,Finset.mem_filter,Finset.mem_image,mem_jetExponents,Nat.lt_succ_iff]
    constructor
    · rintro ⟨hd,le⟩
      have back : a+(d-a) = d := add_tsub_cancel_of_le le
      have eq := congrArg Finsupp.degree back
      rw [map_add] at eq
      exact ⟨d-a,by omega,back⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨by rw [map_add]; omega,le_add_of_nonneg_right (bot_le : (0 : Fin n →₀ ℕ) ≤ z)⟩
  have both := Finset.card_filter_add_card_filter_not (s := S) (p := (a ≤ ·))
  rw [multiples,Finset.card_image_of_injective _ (add_right_injective a)] at both
  have sz (b : ℕ) : (jetExponents n (b+1)).card = (b+n).choose n := by
    simpa only [AffineTerms,Fintype.card_coe] using card_affineTerms n b
  change (S.filter fun d ↦ ¬ a ≤ d).card = _
  rw [show T.card = _ from sz (t-a.degree), show S.card = _ from sz t] at both
  omega

/-- At the hypersurface Hilbert rank, evaluation on any finite family of
field-valued rows gives either an independent polynomial or a nonzero
minor of the indicated monomial evaluation matrix. -/
theorem affineEquation_or_standardMinor {K ι : Type} [Field K] [Finite ι]
    {n e t : ℕ} (g : Poly K n) (deg : g.totalDegree = e) (ht : e ≤ t)
    (x : ι → Vec K n) :
    let m := (t+n).choose n - (t-e+n).choose n
    (∃ G : Poly K n, G.totalDegree ≤ t ∧ ¬ geometric g ∣ geometric G ∧ ∀ i, eval (x i) G = 0) ∨
    ∃ (rows : Fin m ↪ ι) (columns : Fin m → AffineTerms n t),
      rowMinor (affineEvaluationMatrix (x ∘ rows) t) columns ≠ 0 ∧ Function.Injective (fun j ↦ (columns j).val) ∧
      ∀ j, ¬ degLex.degree g ≤ (columns j).val := by
  intro m
  let a := degLex.degree g
  have da : a.degree = e := (degree_degLexDegree (f := g)).trans deg
  let J := (jetExponents n (t+1)).filter (fun d ↦ ¬ a ≤ d)
  have dim : Fintype.card J = m := by
    rw [Fintype.card_coe,affineStandard_card a (da ▸ ht),da]
  let b : Fin m ≃ J := Fintype.equivOfCardEq (by simpa using dim.symm)
  let p (j : Fin m) := (b j).val
  have inj : Function.Injective p := Subtype.val_injective.comp b.injective
  have degree (j : Fin m) : (p j).degree ≤ t := Nat.le_of_lt_succ
    (mem_jetExponents.mp (Finset.mem_filter.mp (b j).property).1)
  let M : Matrix ι (Fin m) K := of fun i j ↦ eval (x i) (monomial (p j) 1)
  by_cases ind : LinearIndependent K M.col
  · obtain ⟨rows,non⟩ := exists_row_minor M ind
    exact Or.inr ⟨rows,fun j ↦ ⟨p j,(Finset.mem_filter.mp (b j).property).1⟩,non,inj,fun j ↦ (Finset.mem_filter.mp (b j).property).2⟩
  · left
    obtain ⟨w,rel,j₀,nw⟩ := Fintype.not_linearIndependent_iff.mp ind
    let G : Poly K n := ∑ j : Fin m, monomial (p j) (w j)
    have coord (j) : G.coeff (p j) = w j := by simp [G,coeff_monomial,inj.eq_iff]
    have non : G ≠ 0 := fun z ↦ nw (by simpa [z] using (coord j₀).symm)
    have support (d) (hd : d ∈ G.support) : ¬ a ≤ d := by
      intro le
      apply (mem_support_iff.mp hd)
      rw [show G = _ from rfl,coeff_sum]
      apply Finset.sum_eq_zero
      intro j _
      have forbidden : ¬ a ≤ p j := (Finset.mem_filter.mp (b j).property).2
      have ne : p j ≠ d := fun eq ↦ forbidden (eq.symm ▸ le)
      simp [coeff_monomial,ne]
    refine ⟨G,totalDegree_finsetSum_le (fun j _ ↦ (totalDegree_monomial_le ..).trans (degree j)),?_,?_⟩
    · let ψ := algebraMap K (Alg K)
      have nz : geometric G ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective ψ ψ.injective)).mpr non
      rintro ⟨q,factor⟩
      have nq : q ≠ 0 := fun z ↦ nz (by simp [factor,z])
      have ng : geometric g ≠ 0 := fun z ↦ nz (by simp [factor,z])
      have top := congrArg degLex.degree factor
      rw [degLex.degree_mul ng nq,show degLex.degree (geometric g) = a from
        degLex.degree_map_of_injective ψ.injective _,show degLex.degree (geometric G) = _ from
        degLex.degree_map_of_injective ψ.injective G] at top
      apply support _ (degLex.degree_mem_support non)
      rw [top]
      exact le_add_of_nonneg_right (bot_le : (0 : Fin n →₀ ℕ) ≤ _)
    · intro i
      simpa only [G,M,Matrix.col_apply,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,Pi.zero_apply,map_sum,eval_monomial,one_mul] using congrFun rel i

/-- At the hypersurface Hilbert rank, evaluation on any finite family of
field-valued rows gives either an independent polynomial or a nonzero
minor of the indicated monomial evaluation matrix. -/
theorem affineEquation_or_evaluationMinor {K ι : Type} [Field K] [Finite ι]
    {n e t : ℕ} (g : Poly K n) (deg : g.totalDegree = e) (ht : e ≤ t)
    (x : ι → Vec K n) :
    let m := (t+n).choose n - (t-e+n).choose n
    (∃ G : Poly K n, G.totalDegree ≤ t ∧ ¬ geometric g ∣ geometric G ∧ ∀ i, eval (x i) G = 0) ∨
    ∃ (rows : Fin m ↪ ι) (columns : Fin m → AffineTerms n t),
      rowMinor (affineEvaluationMatrix (x ∘ rows) t) columns ≠ 0 := by
  rcases affineEquation_or_standardMinor g deg ht x with rel | ⟨rows,cols,h,_,_⟩
  · exact Or.inl rel
  · exact Or.inr ⟨rows,cols,h⟩

/-- For integral solution rows the full field-valued minor already
belongs to the original integral ideal of evaluation minors. -/
theorem auxiliaryEquation_or_fullMinor {K ι : Type} [Field K] [NumberField K] [Finite ι]
    {n e t : ℕ} (g : Poly K n) (deg : g.totalDegree = e) (ht : e ≤ t)
    (x : ι → Vec (Integers K) n) :
    let m := (t+n).choose n - (t-e+n).choose n
    (∃ G : Poly K n, G.totalDegree ≤ t ∧ ¬ geometric g ∣ geometric G ∧
      ∀ i, eval (fun j ↦ (x i j:K)) G = 0) ∨
    ∃ rows : Fin m ↪ ι, monomialIdeal (x ∘ rows) t ≠ ⊥ := by
  intro m
  let φ := algebraMap (Integers K) K
  rcases affineEquation_or_evaluationMinor g deg ht (fun i ↦ φ ∘ x i) with h | ⟨rows,c,non⟩
  · exact Or.inl h
  right
  let E := affineEvaluationMatrix (x ∘ rows) t
  have eq : E.map φ = affineEvaluationMatrix ((fun i ↦ φ ∘ x i) ∘ rows) t := by
    ext i j
    change φ (eval (x (rows i)) (monomial j.val 1)) = eval (φ ∘ x (rows i)) (monomial j.val 1)
    rw [map_eval,map_monomial,map_one]
  refine ⟨rows,fun zero ↦ non ?_⟩
  have mem : rowMinor E c ∈ monomialIdeal (x ∘ rows) t := by
    rw [affineEvaluation_minorIdeal]
    exact Ideal.subset_span (Set.mem_range_self _)
  rw [zero,Submodule.mem_bot] at mem
  rw [← eq,rowMinor_map,mem,map_zero]

end DimensionGrowth
