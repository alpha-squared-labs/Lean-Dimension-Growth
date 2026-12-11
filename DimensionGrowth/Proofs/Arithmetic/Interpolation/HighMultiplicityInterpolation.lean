/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.HighMultiplicityResidueCover
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicResidueCount
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Tactic

/-! Binyamini–Cluckers–Kato, Proposition 11. A homogeneous equation
through the reductions at each selected prime ideal kills every global
interpolation minor simultaneously. The product of the norms is
compared with the original relative archimedean determinant height. -/

@[expose] public noncomputable section
open MvPolynomial Matrix NumberField Module
open scoped Classical BigOperators
namespace DimensionGrowth

private def interpolationTerms (n t : ℕ) : Finset (Fin (n+1) →₀ ℕ) := Finset.univ.finsuppAntidiag t

private theorem interpolationTerms_mem {n t : ℕ} (a : Fin (n+1) →₀ ℕ) : a∈interpolationTerms n t ↔ a.degree=t := by
  simp [interpolationTerms,Finsupp.degree_eq_sum]

private theorem interpolationTerms_card (n t : ℕ) : Fintype.card (interpolationTerms n t)=(t+n).choose n := by
  rw [Fintype.card_coe,interpolationTerms,Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ,Fintype.card_fin,show n+1+t-1=t+n by omega]
  exact Nat.choose_symm_add

private def interpolationForm {R : Type} [CommRing R] {n t : ℕ} (a : interpolationTerms n t → R) : Poly R (n+1) :=
  ∑ i, monomial i.val (a i)

private theorem interpolationForm_homogeneous {R : Type} [CommRing R] {n t : ℕ} (a : interpolationTerms n t → R) :
    (interpolationForm a).IsHomogeneous t :=
  (homogeneousSubmodule (Fin (n+1)) R t).sum_mem (fun i _ ↦ isHomogeneous_monomial _ ((interpolationTerms_mem _).mp i.property))

private theorem interpolationForm_coeff {R : Type} [CommRing R] {n t : ℕ} (a : interpolationTerms n t → R) (i : interpolationTerms n t) :
    (interpolationForm a).coeff i.val=a i := by simp [interpolationForm,coeff_monomial]

private theorem interpolationForm_recover {R : Type} [CommRing R] {n t : ℕ} (P : Poly R (n+1)) (hom : P.IsHomogeneous t) :
    interpolationForm (fun i : interpolationTerms n t ↦ P.coeff i.val)=P := by
  rw [interpolationForm,Finset.sum_coe_sort _ (fun d ↦ monomial d (P.coeff d))]
  have supp : P.support ⊆ interpolationTerms n t := by
    intro a ha
    rw [interpolationTerms_mem,Finsupp.degree_eq_weight_one]
    exact hom (mem_support_iff.mp ha)
  exact (Finset.sum_subset supp (fun a _ ha ↦ by rw [notMem_support_iff.mp ha,map_zero])).symm.trans
      (support_sum_monomial_coeff _)

private def homogeneousEvaluation {R ι : Type} [CommRing R] {n : ℕ} (t : ℕ) (x : ι → Vec R (n+1)) : Matrix ι (interpolationTerms n t) R :=
  of fun i j ↦ eval (x i) (monomial j.val 1)

private theorem interpolationForm_evaluate {R ι : Type} [CommRing R] {n t : ℕ}
    (x : ι → Vec R (n+1)) (a : interpolationTerms n t → R) (i : ι) :
    eval (x i) (interpolationForm a) = ((homogeneousEvaluation t x) *ᵥ a) i := by
  simp only [interpolationForm,homogeneousEvaluation,map_sum,eval_monomial,mulVec,dotProduct,of_apply,one_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm ..

private theorem map_homogeneousEvaluation {R L ι : Type} [CommRing R] [CommRing L] {n : ℕ} (f : R →+* L)
    (t : ℕ) (x : ι → Vec R (n+1)) : (homogeneousEvaluation t x).map f = homogeneousEvaluation t (fun i ↦ f ∘ x i) := by
  ext i j
  exact (MvPolynomial.map_eval f (x i) _).trans (by rw [map_monomial,map_one]; rfl)

/-- The high-order condition is on the actual residue field and the
original homogeneous integral coordinates. -/
def residueOrderAtLeast {K : Type} [Field K] [NumberField K] {n : ℕ} (I : Ideal (𝓞 K))
    (maximal : I.IsMaximal) (F : Poly (𝓞 K) (n+1)) (x : Vec (𝓞 K) (n+1)) (m : ℕ) : Prop :=
  let _ := maximal
  let _ := Ideal.Quotient.field I
  pointOrderAtLeast (MvPolynomial.map (Ideal.Quotient.mk I) F) (Ideal.Quotient.mk I ∘ x) m

/-- A homogeneous equation of exactly the common interpolation degree
at a nonzero prime ideal, for arbitrary multiplicity and input degree. -/
theorem highMultiplicity_residueInterpolation {K ι : Type} [Field K] [NumberField K] {n : ℕ}
    (P : Ideal (𝓞 K)) (np : P≠⊥) (maximal : P.IsMaximal) (F : Poly (𝓞 K) (n+1)) {δ m t : ℕ}
    (hom : F.IsHomogeneous δ) (nF : MvPolynomial.map (Ideal.Quotient.mk P) F≠0) (hm : 0<m)
    (fits : (n+1)*δ < m*(t+1)) (x : ι → Vec (𝓞 K) (n+1)) (high : ∀ i, residueOrderAtLeast P maximal F (x i) m) :
    ∃ G : Poly (𝓞 K ⧸ P) (n+1), G≠0 ∧ G.IsHomogeneous t ∧ ∀ i, eval (Ideal.Quotient.mk P ∘ x i) G=0 := by
  let _ := maximal
  let _ := Ideal.Quotient.field P
  let _ := Ring.HasFiniteQuotients.finiteQuotient np
  let _ := Fintype.ofFinite (𝓞 K ⧸ P)
  let red := Ideal.Quotient.mk P
  have form := hom.map red
  obtain ⟨H,nH,deg,hH,van⟩ := finiteField_highMultiplicity_cover (MvPolynomial.map red F) nF m hm
  rw [form.totalDegree nF] at deg
  have ht : H.totalDegree ≤ t := by
    by_contra! large
    exact (deg.trans_lt fits).not_ge (Nat.mul_le_mul_left _ large)
  refine ⟨H*X 0^(t-H.totalDegree),mul_ne_zero nH (pow_ne_zero _ (X_ne_zero _)),?_,?_⟩
  · convert (hH δ form).mul ((isHomogeneous_X _ _).pow (t-H.totalDegree)) using 1
    omega
  · intro i
    rw [map_mul,van _ (high i),zero_mul]

/-- Interpolation from a degree-t equation on each residue field.
The local equations can be chosen independently at all the prime ideals. -/
theorem residueForms_globalInterpolation {K ι : Type} [Field K] [NumberField K] [Finite ι]
    {n t : ℕ} (x : ι → Vec (𝓞 K) (n+1)) (U : ℝ) (hU : 0≤U) (width : ∀ i j, integralWidth (x i j : K) U)
    (S : Finset (Ideal (𝓞 K))) (maximal : ∀ P∈S, P.IsMaximal)
    (equations : ∀ P∈S, ∃ G : Poly (𝓞 K ⧸ P) (n+1), G≠0 ∧ G.IsHomogeneous t ∧
      ∀ i, eval (Ideal.Quotient.mk P ∘ x i) G=0)
    (budget : (((t+n).choose n).factorial:ℝ)^finrank ℚ K * U^(t*(t+n).choose n) <
      ∏ P∈S, (P.absNorm:ℝ)) :
    ∃ G : Poly K (n+1), G≠0 ∧ G.IsHomogeneous t ∧ ∀ i, eval (algebraMap (𝓞 K) K ∘ x i) G=0 := by
  let f := algebraMap (𝓞 K) K
  let M := homogeneousEvaluation t x
  have dep : ¬LinearIndependent K (M.map f).col := by
    intro ih
    obtain ⟨rows,nz⟩ := exists_row_minor (M.map f) ih
    let A := M.submatrix rows id
    have detMap : ∀ {L : Type} [CommRing L] (red : 𝓞 K →+* L), red A.det=(homogeneousEvaluation t (fun i ↦ red ∘ x (rows i))).det := by
      intro L _ red
      rw [red.map_det]
      exact congrArg det (map_homogeneousEvaluation red t (x ∘ rows))
    have nd : A.det≠0 := by
      intro eq
      apply nz
      exact (f.map_det A).symm.trans ((congrArg f eq).trans (map_zero f))
    have divis (P) (mem : P∈S) : A.det∈P := by
      let _ := maximal P mem
      let _ := Ideal.Quotient.field P
      let red := Ideal.Quotient.mk P
      obtain ⟨G,nG,hG,van⟩ := equations P mem
      obtain ⟨a,ha⟩ := support_nonempty.mpr nG
      let w (i : interpolationTerms n t) := G.coeff i.val
      let j : interpolationTerms n t := ⟨a,(interpolationTerms_mem _).mpr (by rw [Finsupp.degree_eq_weight_one]; exact hG (mem_support_iff.mp ha))⟩
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      rw [detMap]
      apply det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v:=w) (i:=j) _
        (mem_nonZeroDivisors_iff_ne_zero.mpr (mem_support_iff.mp ha))
      funext i
      exact (interpolationForm_evaluate (fun i ↦ red ∘ x (rows i)) w i).symm.trans
        ((congrArg (eval (red ∘ x (rows i))) (interpolationForm_recover G hG)).trans (van (rows i)))
    have lower := certificate_primeNormProduct K S maximal A.det nd divis
    have entry (i j : interpolationTerms n t) : integralWidth ((A i j : 𝓞 K):K) (U^t) := by
      have raw := integralMonomial_width (fun _ ↦ U) (x (rows i)) (width _) j.val
      change integralWidth ((eval (x (rows i)) (monomial j.val (1:𝓞 K)) : 𝓞 K):K) (U^t)
      simpa only [monomialWidth,Finset.prod_pow_eq_pow_sum,←Finsupp.degree_eq_sum,
        (interpolationTerms_mem _).mp j.property] using raw
    have upper := integralDet_width (A.map f) (U^t) (pow_nonneg hU _) entry
    rw [show (A.map f).det=f A.det from (f.map_det A).symm,interpolationTerms_card,←pow_mul] at upper
    have cap := norm_le_relativeWidth (mul_nonneg (by positivity) (pow_nonneg hU _)) A.det upper
    exact budget.not_ge ((by exact_mod_cast lower : (∏ P∈S, (P.absNorm:ℝ)) ≤ (Ideal.span {A.det}).absNorm).trans cap)
  obtain ⟨c,rel,i,ni⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨interpolationForm c,fun eq ↦ ni (by simpa [eq] using (interpolationForm_coeff c i).symm),interpolationForm_homogeneous c,?_⟩
  intro i
  rw [interpolationForm_evaluate (fun i ↦ f ∘ x i) c i,←map_homogeneousEvaluation f t x]
  simpa only [M,mulVec,dotProduct,col_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm]
    using congrFun rel i

/-- Full degree-t interpolation on balanced integral representatives. The
strict norm budget kills every square minor over the number field.
The residue equations may be different at every prime. -/
theorem highMultiplicity_globalInterpolation {K ι : Type} [Field K] [NumberField K] [Finite ι]
    {n t δ m : ℕ} (F : Poly (𝓞 K) (n+1)) (hom : F.IsHomogeneous δ) (hm : 0<m) (fits : (n+1)*δ<m*(t+1))
    (x : ι → Vec (𝓞 K) (n+1)) (U : ℝ) (hU : 0≤U) (width : ∀ i j, integralWidth (x i j : K) U)
    (S : Finset (Ideal (𝓞 K))) (maximal : ∀ P∈S, P.IsMaximal) (nonzero : ∀ P∈S, P≠⊥)
    (reduction : ∀ P∈S, MvPolynomial.map (Ideal.Quotient.mk P) F≠0)
    (high : ∀ P (hP : P∈S) i, residueOrderAtLeast P (maximal P hP) F (x i) m)
    (budget : (((t+n).choose n).factorial:ℝ)^finrank ℚ K * U^(t*(t+n).choose n) <
      ∏ P∈S, (P.absNorm:ℝ)) :
    ∃ G : Poly K (n+1), G≠0 ∧ G.IsHomogeneous t ∧ ∀ i, eval (algebraMap (𝓞 K) K ∘ x i) G=0 := by
  exact residueForms_globalInterpolation x U hU width S maximal
    (fun P hP ↦ highMultiplicity_residueInterpolation P (nonzero P hP) (maximal P hP)
      F hom (reduction P hP) hm fits x (high P hP)) budget

/-- A rank drop tested on any ordered set of original rows, with the
degree and actual relative widths of the columns supplied to the
local determinant proof. -/
theorem homogeneousInterpolation_of_vanishingMinors {K ι : Type} [Field K] [NumberField K] [Finite ι] {n : ℕ}
    (t : ℕ) (x : ι → Vec (𝓞 K) (n+1)) (U : ℝ) (width : ∀ i j, integralWidth (x i j : K) U)
    (van : let s := (t+n).choose n; ∀ (rows : Fin s ↪ ι) (p : Fin s → Poly (𝓞 K) (n+1)),
      (∀ j, (p j).IsHomogeneous t) → (∀ i j, integralWidth ((eval (x (rows i)) (p j):𝓞 K):K) (U^t)) →
      (Matrix.of fun i j ↦ eval (x (rows i)) (p j)).det=0) :
    ∃ G : Poly K (n+1), G≠0 ∧ G.IsHomogeneous t ∧ ∀ i, eval (algebraMap (𝓞 K) K ∘ x i) G=0 := by
  let f := algebraMap (𝓞 K) K
  let M := homogeneousEvaluation t x
  let s := (t+n).choose n
  let e : Fin s ≃ interpolationTerms n t := (Fintype.equivFinOfCardEq (interpolationTerms_card n t)).symm
  have dep : ¬LinearIndependent K (M.map f).col := by
    intro ih
    obtain ⟨rows,nz⟩ := exists_row_minor (M.map f) ih
    let Δ := M.submatrix rows id
    let p (j : Fin s) : Poly (𝓞 K) (n+1) := monomial (e j).val 1
    have degrees (j) : (e j).val.degree=t := (interpolationTerms_mem _).mp (e j).property
    have zero := van (e.toEmbedding.trans rows) p (fun j ↦ isHomogeneous_monomial _ (degrees j))
      (fun i j ↦ by
        change integralWidth ((eval (x (rows (e i))) (monomial (e j).val 1):𝓞 K):K) (U^t)
        simpa only [monomialWidth,Finset.prod_pow_eq_pow_sum,←Finsupp.degree_eq_sum,degrees]
          using integralMonomial_width (fun _ ↦ U) (x (rows (e i))) (width _) (e j).val)
    change (Δ.submatrix e e).det=0 at zero
    rw [det_submatrix_equiv_self] at zero
    exact nz ((f.map_det Δ).symm.trans ((congrArg f zero).trans (map_zero f)))
  obtain ⟨c,rel,i,ni⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨interpolationForm c,fun eq ↦ ni (by simpa [eq] using (interpolationForm_coeff c i).symm),interpolationForm_homogeneous c,?_⟩
  intro i
  rw [interpolationForm_evaluate (fun i ↦ f ∘ x i) c i,←map_homogeneousEvaluation f t x]
  simpa only [M,mulVec,dotProduct,col_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm]
    using congrFun rel i

/-- Plane interpolation specialized to three homogeneous coordinates. -/
theorem ternaryInterpolation_of_vanishingMinors {K ι : Type} [Field K] [NumberField K] [Finite ι]
    (t : ℕ) (x : ι → Vec (𝓞 K) 3) (U : ℝ) (width : ∀ i j, integralWidth (x i j : K) U)
    (van : let s := (t+2).choose 2; ∀ (rows : Fin s ↪ ι) (p : Fin s → Poly (𝓞 K) 3),
      (∀ j, (p j).IsHomogeneous t) → (∀ i j, integralWidth ((eval (x (rows i)) (p j):𝓞 K):K) (U^t)) →
      (Matrix.of fun i j ↦ eval (x (rows i)) (p j)).det=0) :
    ∃ G : Poly K 3, G≠0 ∧ G.IsHomogeneous t ∧ ∀ i, eval (algebraMap (𝓞 K) K ∘ x i) G=0 := by
  exact homogeneousInterpolation_of_vanishingMinors (n:=2) t x U width van

end DimensionGrowth
