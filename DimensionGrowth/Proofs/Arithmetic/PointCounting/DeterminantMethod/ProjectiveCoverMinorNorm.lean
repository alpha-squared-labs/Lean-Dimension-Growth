/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverEvaluation
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.EvaluationMinorNorm
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes

/-! Complementary minors over the original ring of integers in a
projective chart. At each finite place the homogeneous evaluation rows and
the multiplication columns contribute their actual determinantal ideals. -/

public noncomputable section
open MvPolynomial Matrix Module NumberField
open scoped Classical BigOperators
namespace DimensionGrowth

theorem projectiveChart_minorNormIdentity {K : Type} [Field K] [NumberField K] {n m : ℕ} (h δ : ℕ)
    (dim : m + Fintype.card (AffineTerms n h) = Fintype.card (AffineTerms n (h+δ)))
    (g : Poly (𝓞 K) n) (deg : g.totalDegree ≤ δ) (ng : g ≠ 0) (x : Fin m → Vec (𝓞 K) (n+1))
    (first : ∀ i, x i 0 ≠ 0)
    (on : ∀ i, eval (firstChartCoordinates ((algebraMap (𝓞 K) K) ∘ x i))
      (MvPolynomial.map (algebraMap (𝓞 K) K) g) = 0)
    (nonzero : rowMinorIdeal (projectiveChartEvaluation x (h+δ)) ≠ ⊥) :
    ∃ c : Fin m → AffineTerms n (h+δ),
      let s := Fintype.card (AffineTerms n h)
      let E := projectiveChartEvaluation x (h+δ)
      (Ideal.span {g.coeff 0}).absNorm^s * (rowMinorIdeal E).absNorm =
        (Ideal.span {rowMinor E c}).absNorm * (affineCoefficientIdeal g).absNorm^s := by
  let φ := algebraMap (𝓞 K) K
  let f := MvPolynomial.map φ g
  let X := projectiveChartEvaluation x (h+δ)
  let y (i : Fin m) := firstChartCoordinates (φ ∘ x i)
  let Y := affineEvaluationMatrix y (h+δ)
  let A := filteredMultiplication g h δ
  have non : f ≠ 0 := (map_ne_zero_iff _ (map_injective φ RingOfIntegers.coe_injective)).mpr ng
  have df : f.totalDegree ≤ δ := (Finset.sup_mono (support_map_subset φ g)).trans deg
  have full : ∃ b, rowMinor X b ≠ 0 := by
    by_contra! all
    apply nonzero
    exact eq_bot_iff.mpr (Ideal.span_le.mpr (by rintro _ ⟨c,rfl⟩; exact Ideal.mem_bot.mpr (all c)))
  obtain ⟨b,nb⟩ := full
  have ny : rowMinor Y b ≠ 0 := by
    intro z
    have rel := projectiveChart_minorScale x first b
    change φ (rowMinor X b) = _*rowMinor Y b at rel
    rw [z,mul_zero] at rel
    exact nb ((map_eq_zero_iff φ RingOfIntegers.coe_injective).mp rel)
  have kernel := affineEvaluation_kernel y f df non on dim ⟨b,ny⟩
  let a (i : Fin m) := (φ (x i 0))^(h+δ)
  have an (i) : a i ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (first i))
  have row (i) : (X.map φ).row i = a i • Y.row i := by
    funext d
    change φ (projectiveChartEntry (x i) d) = a i*_
    rw [map_projectiveChartEntry,projectiveChartEntry_scale _ ((map_ne_zero_iff φ
      RingOfIntegers.coe_injective).mpr (first i))]
    rfl
  have inc : LinearMap.ker (A.map φ).mulVecLin ≤ Submodule.span K (Set.range (X.map φ).row) := by
    rw [show A.map φ = _ from map_filteredMultiplication φ g h δ,← kernel]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have mem : (X.map φ).row i ∈ Submodule.span K (Set.range (X.map φ).row) := Submodule.subset_span (Set.mem_range_self (f := (X.map φ).row) i)
    rw [row] at mem
    have scaled := (Submodule.span K (Set.range (X.map φ).row)).smul_mem (a i)⁻¹ mem
    change Y.row i ∈ Submodule.span K (Set.range (X.map φ).row)
    simpa only [smul_smul,inv_mul_cancel₀ (an i),one_smul] using scaled
  obtain ⟨split,small,_⟩ := affineTerms_complement n h δ m dim
  have ideals := complementaryMinor_ideals φ RingOfIntegers.coe_injective X A split inc
    (by simpa only [A,map_filteredMultiplication] using filteredMultiplication_independent df non h)
  have low : rowMinor A (split ∘ Sum.inr) = g.coeff 0 ^ Fintype.card (AffineTerms n h) :=
    filteredMultiplication_constantMinor g _ small
  rw [low,← Ideal.span_singleton_pow,show rowMinorIdeal A = _ from
    filteredMultiplication_minorContent g h δ ng deg] at ideals
  exact ⟨split ∘ Sum.inl,by simpa only [map_mul,map_pow] using congrArg Ideal.absNorm ideals⟩

/-- Degree-t homogeneous monomials on balanced integral rows have relative
width U^t even when the first coordinate is a nonunit. -/
theorem projectiveChartEntry_width {K : Type} [Field K] [NumberField K] {n t : ℕ} {U : ℝ}
    (x : Vec (𝓞 K) (n+1)) (width : ∀ j, integralWidth (x j : K) U) (d : AffineTerms n t) :
    integralWidth ((projectiveChartEntry x d : 𝓞 K) : K) (U^t) := by
  let k := finrank ℚ K
  refine ⟨(projectiveChartEntry x d).property,fun v ↦ ?_⟩
  have hU : 0 ≤ U := (pow_nonneg (apply_nonneg v (x 0:K)) k).trans ((width 0).2 v)
  have bound : (∏ i, ((v (x i.succ : K))^k)^d.val i) ≤ U^d.val.degree := by
    rw [Finsupp.degree_eq_sum,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦
      pow_le_pow_left₀ (pow_nonneg (apply_nonneg ..) _) ((width i.succ).2 v) _)
  have first := pow_le_pow_left₀ (pow_nonneg (apply_nonneg v (x 0:K)) k) ((width 0).2 v) (t-d.val.degree)
  change (v ((algebraMap (𝓞 K) K) (projectiveChartEntry x d)))^k ≤ _
  simp only [projectiveChartEntry,eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    map_mul,map_pow,map_prod,mul_pow,← Finset.prod_pow]
  rw [pow_right_comm]
  calc
    _ ≤ U^(t-d.val.degree)*U^d.val.degree := mul_le_mul first (by
      change (∏ i, (v (x i.succ:K)^d.val i)^k) ≤ U^d.val.degree
      simpa only [pow_right_comm _ _ k] using bound) (Finset.prod_nonneg (fun i _ ↦ by positivity))
      (pow_nonneg hU _)
    _ = U^t := by rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_jetExponents.mp d.property))]

/-- An upper bound for the original homogeneous evaluation ideal, with the
power of the constant coefficient and the actual content both retained. -/
theorem projectiveChart_constantNormBound {K : Type} [Field K] [NumberField K] {n m : ℕ} (h δ : ℕ)
    (dim : m + Fintype.card (AffineTerms n h) = Fintype.card (AffineTerms n (h+δ)))
    (g : Poly (𝓞 K) n) (deg : g.totalDegree ≤ δ) (ng : g ≠ 0) (x : Fin m → Vec (𝓞 K) (n+1))
    (first : ∀ i, x i 0 ≠ 0)
    (on : ∀ i, eval (firstChartCoordinates ((algebraMap (𝓞 K) K) ∘ x i))
      (MvPolynomial.map (algebraMap (𝓞 K) K) g) = 0)
    (nonzero : rowMinorIdeal (projectiveChartEvaluation x (h+δ)) ≠ ⊥)
    {U : ℝ} (hU : 0 ≤ U) (width : ∀ i j, integralWidth (x i j : K) U) :
    let s := Fintype.card (AffineTerms n h)
    let E := projectiveChartEvaluation x (h+δ)
    ((Ideal.span {g.coeff 0}).absNorm:ℝ)^s * (rowMinorIdeal E).absNorm ≤
      (m.factorial:ℝ)^finrank ℚ K * U^((h+δ)*m) * (affineCoefficientIdeal g).absNorm^s := by
  intro s E
  obtain ⟨c,identity⟩ := projectiveChart_minorNormIdentity h δ dim g deg ng x first on nonzero
  let φ := algebraMap (𝓞 K) K
  let M := E.submatrix id c
  have cap := integralDet_width (M.map φ) (U^(h+δ)) (pow_nonneg hU _) (fun i j ↦
    projectiveChartEntry_width (x i) (width i) (c j))
  have det : (M.map φ).det = (M.det:K) := (φ.map_det M).symm
  rw [det,Fintype.card_fin,← pow_mul] at cap
  have norm := norm_le_relativeWidth (mul_nonneg (by positivity) (pow_nonneg hU _)) M.det cap
  have eq : ((Ideal.span {g.coeff 0}).absNorm:ℝ)^s * (rowMinorIdeal E).absNorm =
      (Ideal.span {rowMinor E c}).absNorm * ((affineCoefficientIdeal g).absNorm:ℝ)^s := by exact_mod_cast identity
  rw [eq]
  exact mul_le_mul_of_nonneg_right norm (by positivity)

end DimensionGrowth
