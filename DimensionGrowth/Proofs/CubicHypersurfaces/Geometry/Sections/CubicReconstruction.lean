/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The choice of a nonsingular row minor adapts the field argument of the
Tau Ceti contributors in LinearAlgebra.Matrix.Rank (Apache 2.0).
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
public import DimensionGrowth.Statements.Lattices
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.Order.AbsoluteValue.Int

/-! Integral reconstruction of the coefficients of quadrics and cubics from their zeros (the
height and projection reductions and the two-prime differencing estimate). -/

public noncomputable section
open MvPolynomial NumberField
open scoped BigOperators

namespace DimensionGrowth

/-- Over a field, independent columns admit an invertible square restriction
to original rows. -/
theorem exists_row_minor {k ι α : Type*} [Field k] [Finite ι] [Fintype α]
    [DecidableEq α] (M : Matrix ι α k) (h : LinearIndependent k M.col) :
    ∃ rows : α ↪ ι, (M.submatrix rows id).det ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  have hspan : Submodule.span k (Set.range M.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_span_range_row, ← M.rank_transpose, h.rank_matrix (M := M.transpose),
      Module.finrank_fintype_fun_eq_card]
  obtain ⟨B, _, _, hB, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty k M.row) (Set.empty_subset (Set.univ : Set ι))
  have htop : ⊤ ≤ Submodule.span k (Set.range fun i : B ↦ M.row i) := by
    rw [← Set.image_eq_range, ← hspan, Submodule.span_le, ← Set.image_univ]
    exact hB
  have hcard : Fintype.card α = Fintype.card B := by
    rw [← Module.finrank_fintype_fun_eq_card (R := k),
      Module.finrank_eq_card_basis (Module.Basis.mk hli htop)]
  let e := Fintype.equivOfCardEq hcard
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp (hli.comp e e.injective))).ne_zero⟩

/-- The determinant is integral with relative width bounded by the
product of the row widths times (t!)^[K:ℚ]. -/
theorem integralDet_rowWidths {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (U : ι → ℝ) (hU : ∀ i, 0 ≤ U i) (h : ∀ i j, integralWidth (M i j) (U i)) :
    integralWidth M.det (((Fintype.card ι).factorial : ℝ) ^ Module.finrank ℚ K * ∏ i, U i) := by
  classical
  let A : Matrix ι ι (Integers K) := Matrix.of fun i j ↦ ⟨M i j, (h i j).1⟩
  have hdet : (A.det : K) = M.det := (RingHom.map_det (algebraMap (Integers K) K) A)
  refine ⟨hdet ▸ A.det.property, ?_⟩
  intro v
  let r := Module.finrank ℚ K
  let T (i) := (U i)^((r : ℝ)⁻¹)
  have hr : r ≠ 0 := Module.finrank_pos.ne'
  have hp (i) : T i^r = U i := Real.rpow_inv_natCast_pow (hU i) hr
  have hent (i j) : v (M i j) ≤ T i :=
    le_of_pow_le_pow_left₀ hr (Real.rpow_nonneg (hU i) _) (((h i j).2 v).trans_eq (hp i).symm)
  have hb : v M.det ≤ (Fintype.card ι).factorial * ∏ i, T i := by
    rw [Matrix.det_apply]
    refine (v.val.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm ι, ∏ i, T i := Finset.sum_le_sum fun σ _ ↦ by
        rw [v.val.map_units_int_smul, map_prod, ← Equiv.prod_comp σ T]
        exact Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ apply_nonneg v (M (σ i) i))
          (fun i _ ↦ hent (σ i) i)
      _ = _ := by simp [Fintype.card_perm]
  have hpow := pow_le_pow_left₀ (apply_nonneg ..) hb r
  simpa only [mul_pow, ← Finset.prod_pow, hp] using hpow

/-- The common-width specialization for the evaluation matrix. -/
theorem integralDet_width {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (U : ℝ) (hU : 0 ≤ U) (h : ∀ i j, integralWidth (M i j) U) :
    integralWidth M.det (((Fintype.card ι).factorial : ℝ) ^ Module.finrank ℚ K * U^Fintype.card ι) := by
  simpa using integralDet_rowWidths M (fun _ ↦ U) (fun _ ↦ hU) h

private def monomialValue {K : Type*} [CommSemiring K] {n : ℕ}
    (x : Vec K n) (e : Fin n →₀ ℕ) := e.prod (fun i a ↦ x i ^ a)

private theorem monomial_width {K : Type} [Field K] [NumberField K] {n d : ℕ}
    {x : Vec K n} {B : ℝ} (hB : 1 ≤ B) (hx : x ∈ integralBox K n B) {F : Poly K n} (hF : F.totalDegree ≤ d)
    {e : Fin n →₀ ℕ} (he : e ∈ F.support) : integralWidth (monomialValue x e) (B^d) := by
  classical
  unfold monomialValue Finsupp.prod
  refine ⟨?_, ?_⟩
  · exact (integralClosure ℤ K).prod_mem (fun i _ ↦ (integralClosure ℤ K).pow_mem (hx.1 i) _)
  intro v
  simp only [map_prod, map_pow, ← Finset.prod_pow]
  apply le_trans _ (pow_le_pow_right₀ hB ((le_totalDegree he).trans hF))
  change _ ≤ B ^ (∑ i ∈ e.support, e i)
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro i _
  rw [pow_right_comm]
  exact pow_le_pow_left₀ (pow_nonneg (apply_nonneg ..) _) (hx.2 i v) _

theorem homogeneousSupport_card {k : Type*} [Field k] {n d : ℕ} {F : Poly k n}
    (hf : F.IsHomogeneous d) : F.support.card ≤ (n+d-1).choose d := by
  classical
  let embed (j : F.support) : Sym (Fin n) d := (Sym.equivNatSum _ _).symm
    ⟨j.val, (hf.degree_eq_sum_deg_support j.property).symm⟩
  have hinj : Function.Injective embed := by
    intro i j h
    apply Subtype.ext
    exact Subtype.mk.inj ((Sym.equivNatSum _ _).symm.injective h)
  simpa [Sym.card_sym_eq_choose, Nat.add_assoc] using Fintype.card_le_of_injective embed hinj

/-- If G has no larger degree and misses a nonzero coefficient of F,
then F cannot divide G even after extension to the algebraic closure. -/
theorem missingCoefficient_not_dvd {K : Type*} [Field K] {n : ℕ} {F G : Poly K n}
    (hg : G ≠ 0) (hd : G.totalDegree ≤ F.totalDegree) (e : Fin n →₀ ℕ)
    (hfe : F.coeff e ≠ 0) (hge : G.coeff e = 0) : ¬ geometric F ∣ geometric G := by
  let ι := algebraMap K (Alg K)
  have hG : geometric G ≠ 0 := fun h ↦ hg (MvPolynomial.map_injective ι ι.injective (h.trans (map_zero _).symm))
  rintro ⟨q, heq⟩
  have hq : q ≠ 0 := fun h ↦ hG (by simp [heq, h])
  have hF : geometric F ≠ 0 := fun h ↦ hG (by simp [heq,h])
  have deg (P : Poly K n) : (geometric P).totalDegree = P.totalDegree := by
    change (MvPolynomial.map ι P).totalDegree = _
    simp only [totalDegree,support_map_of_injective P ι.injective]
  have bound := (deg G).le.trans (hd.trans (deg F).ge)
  rw [heq,totalDegree_mul_of_isDomain hF hq] at bound
  have hC := (totalDegree_eq_zero_iff_eq_C (p := q)).mp (by omega)
  obtain ⟨a, rfl⟩ : ∃ a, q = C a := ⟨_, hC⟩
  have ha : a ≠ 0 := fun ha ↦ hq (by simp [ha])
  have hc := congrArg (fun P : Poly (Alg K) n ↦ P.coeff e) heq
  rw [mul_comm, coeff_C_mul] at hc
  simp only [geometric, coeff_map, hge, map_zero] at hc
  exact (mul_ne_zero ha ((map_ne_zero ι).mpr hfe)) hc.symm

/-- Evaluation minors either give a bounded integral model or exhibit
a second equation on the box which is not divisible by F geometrically.
Keeping that equation allows a subsequent pullback to the original box. -/
theorem supportedRelation_or_reconstruction (K : Type) [Field K] [NumberField K] (n d t : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ B ≥ (1:ℝ), ∀ F : Poly K n, F ≠ 0 → F.totalDegree ≤ d → F.support.card - 1 ≤ t →
      (∃ G : Poly K n, G.support ⊆ F.support ∧ G.totalDegree ≤ F.totalDegree ∧ ¬geometric F ∣ geometric G ∧
        ∀ x ∈ zeroBox F B, eval x G = 0) ∨ ∃ a : K, a ≠ 0 ∧ largeCoefficients (a • F) (C*B^(d*t)) := by
  classical
  let r := Module.finrank ℚ K
  let C := max 1 ((t.factorial : ℝ)^r)
  refine ⟨C,le_max_left ..,?_⟩
  intro B hB F hF deg slots
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero hF
  have haS := mem_support_iff.mpr ha
  let J := F.support.erase a
  let Z := zeroBox F B
  let := (zeroBox_finite F B hB).fintype
  let M : Matrix Z J K := Matrix.of fun x j ↦ monomialValue x.val j.val
  have hjS (j : J) : j.val ∈ F.support := (Finset.mem_erase.mp j.property).2
  have hrow (x : Z) :
      (∑ j : J, F.coeff j.val * M x j) + F.coeff a * monomialValue x.val a = 0 := by
    have heval : eval x.val F = ∑ e ∈ F.support, F.coeff e * monomialValue x.val e := by
      simpa only [map_sum, eval_monomial, monomialValue] using congrArg (eval x.val) F.as_sum
    rw [← x.property.2, heval]
    change (∑ j : J, (fun e ↦ F.coeff e * monomialValue x.val e) j.val) + _ = _
    rw [Finset.sum_coe_sort J (fun e ↦ F.coeff e * monomialValue x.val e)]
    exact F.support.sum_erase_add _ haS
  by_cases hli : LinearIndependent K M.col
  · right
    obtain ⟨rows, hD⟩ := exists_row_minor M hli
    let D := M.submatrix rows id
    have hcard : Fintype.card J ≤ t := by
      rw [Fintype.card_coe, show J = F.support.erase a from rfl, Finset.card_erase_of_mem haS]
      exact slots
    have hbound (N : Matrix J J K) (hN : ∀ i j, integralWidth (N i j) (B^d)) :
        integralWidth N.det (C * B^(d*t)) := by
      obtain ⟨hNI, hNv⟩ := integralDet_width N _ (by positivity) hN
      refine ⟨hNI, fun v ↦ (hNv v).trans ?_⟩
      rw [← pow_mul]
      apply mul_le_mul _ (pow_le_pow_right₀ hB (Nat.mul_le_mul_left d hcard))
        (by positivity) (zero_le_one.trans (le_max_left 1 _))
      exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le hcard)) r).trans
        (le_max_right ..)
    have hentry (i j : J) : integralWidth (D i j) (B^d) :=
      monomial_width hB (rows i).property.1 deg (hjS j)
    have hzero (i : J) : integralWidth (-monomialValue (rows i).val a) (B^d) := by
      obtain ⟨hI, hv⟩ := monomial_width hB (rows i).property.1 deg haS
      exact ⟨hI.neg, fun v ↦ by
        change v.val (-_) ^ _ ≤ _
        rw [v.val.map_neg]
        exact hv v⟩
    let b (i : J) := -monomialValue (rows i).val a
    let u (j : J) := F.coeff j.val / F.coeff a
    have heqb : (fun i : J ↦ ∑ j : J, u j • D i j) = b := by
      funext i
      simp only [u, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
      apply (div_eq_iff ha).mpr
      have hsum := eq_neg_of_add_eq_zero_left (hrow (rows i))
      simpa only [D, Matrix.submatrix_apply, id_eq, b, neg_mul, mul_comm (F.coeff a)] using hsum
    refine ⟨D.det / F.coeff a, div_ne_zero hD ha, ?_⟩
    intro e he
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    have heS : e ∈ F.support := by
      apply mem_support_iff.mpr
      intro he₀
      exact mem_support_iff.mp he (by simp [he₀])
    by_cases hea : e = a
    · subst e
      rw [div_mul_cancel₀ _ ha]
      exact hbound D hentry
    let j : J := ⟨e, Finset.mem_erase.mpr ⟨hea, heS⟩⟩
    have hrep := Matrix.det_updateCol_sum D j u
    rw [heqb, smul_eq_mul] at hrep
    have hcoeff : D.det / F.coeff a * F.coeff e = (D.updateCol j b).det := by
      rw [hrep]
      change _ = F.coeff e / F.coeff a * D.det
      ring
    rw [hcoeff]
    apply hbound
    intro i l
    by_cases h : l = j
    · subst l
      simpa [b] using hzero i
    · simpa [Matrix.updateCol_ne h] using hentry i l
  · left
    obtain ⟨u, hsum, j₀, hu⟩ := Fintype.not_linearIndependent_iff.mp hli
    let G : Poly K n := ∑ j : J, monomial j.val (u j)
    have hgCoeff (j : J) : G.coeff j.val = u j := by
      simp [G, coeff_monomial]
    have hgA : G.coeff a = 0 := by
      simp only [G, coeff_sum, coeff_monomial]
      exact Finset.sum_eq_zero (fun j _ ↦ ite_eq_right (Finset.mem_erase.mp j.property).1)
    have hg : G ≠ 0 := fun h ↦ hu (by simpa [h] using (hgCoeff j₀).symm)
    have hd : G.totalDegree ≤ F.totalDegree := totalDegree_finsetSum_le fun j _ ↦
      (totalDegree_monomial_le j.val (u j)).trans (le_totalDegree (hjS j))
    have hvan (x : Vec K n) (hx : x ∈ Z) : eval x G = 0 := by
      simpa only [G, map_sum, eval_monomial, Pi.zero_apply, M, Matrix.col_apply, Matrix.of_apply, monomialValue,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hsum (⟨x,hx⟩ : Z)
    have supported : G.support ⊆ F.support := by
      intro m hm
      by_contra outside
      apply mem_support_iff.mp hm
      simp only [G,coeff_sum,coeff_monomial]
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right ?_
      intro eq
      exact outside (eq ▸ hjS j)
    exact ⟨G,supported,hd,missingCoefficient_not_dvd hg hd a ha hgA,hvan⟩

theorem polynomialRelation_or_reconstruction (K : Type) [Field K] [NumberField K] (n d t : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ B ≥ (1:ℝ), ∀ F : Poly K n, F ≠ 0 → F.totalDegree ≤ d → F.support.card - 1 ≤ t →
      (∃ G : Poly K n, G.totalDegree ≤ F.totalDegree ∧ ¬geometric F ∣ geometric G ∧
        ∀ x ∈ zeroBox F B, eval x G = 0) ∨ ∃ a : K, a ≠ 0 ∧ largeCoefficients (a • F) (C*B^(d*t)) := by
  obtain ⟨C,one,cases⟩ := supportedRelation_or_reconstruction K n d t
  exact ⟨C,one,fun B hB F nz deg slots ↦
    (cases B hB F nz deg slots).imp_left fun ⟨G,_,rest⟩ ↦ ⟨G,rest⟩⟩

/-- Reconstruction on the original affine box from the active monomials.
The bound t on the number of other coefficients controls the minor size. -/
theorem polynomialCoefficient_reconstruction (K : Type) [Field K] [NumberField K] (n d t : ℕ) (hd₃ : d ≤ 3) :
    ∃ C : ℝ, ∀ B ≥ (1 : ℝ), ∀ F : Poly K n, Irreducible (geometric F) → F.totalDegree ≤ d →
      F.support.card - 1 ≤ t → CardBound (zeroBox F B) (C * B^((n : ℝ)-2)) ∨
        ∃ a : K, a ≠ 0 ∧ largeCoefficients (a • F) (C * B^(d*t)) := by
  obtain ⟨C,_,model⟩ := polynomialRelation_or_reconstruction K n d t
  obtain ⟨D,_,cut⟩ := secondEquationBox_bound K n
  refine ⟨max C D,?_⟩
  intro B hB F irr deg slots
  have nf : F ≠ 0 := fun h ↦ irr.ne_zero (by simp [h,geometric])
  rcases model B hB F nf deg slots with ⟨G,dG,proper,vanishes⟩ | ⟨a,na,coeff⟩
  · left
    obtain ⟨finite, bound⟩ := cut B hB F G irr (deg.trans hd₃) (dG.trans (deg.trans hd₃)) proper vanishes
    exact ⟨finite, bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (zero_le_one.trans hB) _))⟩
  · refine Or.inr ⟨a,na,fun u hu ↦ ?_⟩
    exact ⟨(coeff u hu).1,fun v ↦ ((coeff u hu).2 v).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (zero_le_one.trans hB) _))⟩

/-- For a homogeneous form, at most binom(n+d−1,d)−1 columns are needed. -/
theorem formCoefficient_reconstruction (K : Type) [Field K] [NumberField K] (n d : ℕ) (hd₃ : d ≤ 3) :
    ∃ C : ℝ, ∀ B ≥ (1 : ℝ), ∀ F : Poly K n, geoForm d F →
      CardBound (zeroBox F B) (C * B^((n : ℝ)-2)) ∨ ∃ a : K, a ≠ 0 ∧
        largeCoefficients (a • F) (C * B^(d*((n+d-1).choose d-1 : ℕ))) := by
  obtain ⟨C,h⟩ := polynomialCoefficient_reconstruction K n d ((n+d-1).choose d-1) hd₃
  exact ⟨C,fun B hB F hf ↦ h B hB F hf.2 hf.1.totalDegree_le
    (Nat.sub_le_sub_right (homogeneousSupport_card hf.1) _)⟩

/-- The quadratic specialization used before completing the binary square in the height and
projection reductions. -/
theorem quadricCoefficient_reconstruction (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, ∀ B ≥ (1 : ℝ), ∀ F : Poly K n, geoForm 2 F →
      CardBound (zeroBox F B) (C * B^((n : ℝ)-2)) ∨ ∃ a : K, a ≠ 0 ∧
        largeCoefficients (a • F) (C * B^(2*((n+1).choose 2-1 : ℕ))) :=
  formCoefficient_reconstruction K n 2 (by decide)

/-- The cubic specialization used for good reduction in the two-prime differencing estimate. -/
theorem cubicCoefficient_reconstruction (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, ∀ B ≥ (1 : ℝ), ∀ F : Poly K n, geoForm 3 F →
      CardBound (zeroBox F B) (C * B^((n : ℝ)-2)) ∨ ∃ a : K, a ≠ 0 ∧
        largeCoefficients (a • F) (C * B^(3*((n+2).choose 3-1 : ℕ))) :=
  formCoefficient_reconstruction K n 3 (by decide)

end DimensionGrowth
