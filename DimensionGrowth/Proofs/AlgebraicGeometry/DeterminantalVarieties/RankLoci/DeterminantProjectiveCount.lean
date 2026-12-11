/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantIntegralCount
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixNonvertex
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import Mathlib.Algebra.MvPolynomial.Funext

/-! Passage from an integral box to the projective height in the determinant and hyperplane-section counts.
An evaluation-minor bound or one scalar multiple of the original cubic
suffices. The cube root used to rescale the matrix frame is taken only
over the algebraic closure. -/

public noncomputable section
open Module NumberField MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

theorem determinantSection_scale {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ}
    {F : Poly k n} {a : k} (ha : a ≠ 0) (model : determinantSection F r) :
    determinantSection (a • F) r := by
  obtain ⟨N,L,rank,image,value⟩ := model
  obtain ⟨s,root⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 3)
  have ns : s ≠ 0 := fun h ↦ ha (by simpa [h] using root.symm)
  refine ⟨N,s • L,rank,?_,?_⟩
  · rw [←image]
    change ((s • L).range : Set (Mat k 3)) = (L.range : Set (Mat k 3))
    rw [LinearMap.range_smul L s ns]
  intro x
  rw [smul_eq_C_mul,map_mul,eval_C,value,LinearMap.smul_apply,det_smul,Fintype.card_fin,root]

/-- Reconstruct coefficients on the actual integral height box. The
geometric trace-normal rank is unchanged by the reconstructed scalar. -/
theorem determinantSection_projectiveOfIntegral (K : Type) [Field K] [NumberField K]
    (n r : ℕ) [Nonempty (Fin n)]
    (integral : ∀ A : ℝ, 1 ≤ A → ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (F : Poly (𝓞 K) n),
      F.IsHomogeneous 3 → (∀ d, integralWidth (F.coeff d : K) (B^A)) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → determinantSection (geometric f) r → CardBound (zeroBox f B) (c*B^((n:ℝ)-2))) :
    sharp K n (fun F _ ↦ determinantSection (geometric F) r) := by
  obtain ⟨v,rec⟩ := cubicCoefficient_reconstruction K n
  let t := 3*((n+2).choose 3-1)
  obtain ⟨A,hA,absorb⟩ := constant_times_power_bound (max 1 v) t
  obtain ⟨c,cp,B₀,box⟩ := integral A hA
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,mo,transfer⟩ := projectiveBoxInCoordinates idCoord
  let U := max M B₀
  let d := (n:ℝ)-2
  have uo : 1 ≤ U := mo.trans (le_max_left ..)
  have up := zero_lt_one.trans_le uo
  refine ⟨max c v * U^d,mul_pos (cp.trans_le (le_max_left ..)) (Real.rpow_pos_of_pos up _),?_⟩
  intro F geo B two model
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  let T := U*B
  have large : B₀ ≤ T := (le_max_right M B₀).trans (le_mul_of_one_le_right up.le one)
  have t₂ : 2 ≤ T := two.trans (le_mul_of_one_le_left bp.le uo)
  have to₁ : 1 ≤ T := by linarith
  have tp := zero_lt_one.trans_le to₁
  have bound : CardBound (zeroBox F T) (max c v*T^d) := by
    rcases rec T to₁ F geo with counted | ⟨a,na,coeff⟩
    · exact counted.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg tp.le _))
    let G := a • F
    have geom : geoForm 3 G := geoForm_scale geo na
    have scale : geometric G = algebraMap K (Alg K) a • geometric F := by
      simp only [G,geometric,smul_eq_C_mul,map_mul,map_C]
    have sameModel : determinantSection (geometric G) r :=
      scale ▸ determinantSection_scale (by simpa only [map_zero] using (algebraMap K (Alg K)).injective.ne na) model
    have power : v*T^t ≤ T^A := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) v) (pow_nonneg tp.le _)).trans
      (by simpa only [Real.rpow_natCast] using absorb T t₂)
    have width : largeCoefficients G (T^A) := fun e he ↦ ⟨(coeff e he).1,fun z ↦ ((coeff e he).2 z).trans power⟩
    have height := Real.one_le_rpow to₁ (zero_le_one.trans hA)
    obtain ⟨P,eq,hom,_⟩ := integralFormModel G geom.1 height width
    have all (e) : integralWidth (P.coeff e:K) (T^A) := by
      rw [show (P.coeff e:K)=G.coeff e by rw [←eq,coeff_map]]
      by_cases he : e∈G.support
      · exact width e he
      rw [notMem_support_iff.mp he]
      exact ⟨isIntegral_zero,fun z ↦ by simp [finrank_pos.ne']; exact zero_le_one.trans height⟩
    have result := box T large P hom all (eq ▸ geom) (eq ▸ sameModel)
    have same : zeroBox (map (algebraMap (𝓞 K) K) P) T = zeroBox F T := by
      rw [eq]
      ext x
      simp [G,zeroBox,smul_eq_C_mul,na]
    rw [same] at result
    exact result.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg tp.le _))
  have heights := transfer F geo.1 B one
  rw [show linearPullback idCoord.toLinearMap F=F from MvPolynomial.funext (fun x ↦ eval_linearPullback _ x F)] at heights
  have enlarged : zeroBox F (M*B) ⊆ zeroBox F T := fun x hx ↦
    ⟨⟨hx.1.1,fun i z ↦ (hx.1.2 i z).trans (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩,hx.2⟩
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (heights.trans (Set.ncard_le_ncard enlarged bound.1))).trans
    (bound.2.trans_eq ?_)⟩
  change max c v*(U*B)^d=max c v*U^d*B^(d+0)
  rw [Real.mul_rpow up.le bp.le,add_zero,mul_assoc]

/-- A fixed effective table at every good residue field gives a sharp
projective estimate over each fixed number field, for every vertex
dimension and every height at least two. -/
theorem determinantSection_sharpOfRows (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n r m : ℕ) (dimension : (if r=0 then 9 else 8) = m)
    (table : List (ℝ × ℕ)) (exps : ∀ a ∈ table, 5*a.1-a.2 ≤ 4*(m:ℝ)-13)
    (localRows : ∃ C ≥ (0:ℝ), ∃ b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (G : Poly k n) (ψ : AddChar k ℂ), geoForm 3 G → ψ ≠ 1 → determinantSection (geometric G) r →
      ∃ V : Vec k (n+n) → ℂ, rows V (quotientFrequencyTable (n-m) table) b C ∧
        ∀ h ∉ vertex G, ∀ l, ‖correlationFT ψ (centered G Set.univ) h l‖ ≤ ‖V (Fin.append h l)‖) :
    sharp K n (fun F _ ↦ determinantSection (geometric F) r) := by
  by_cases fits : m ≤ n
  swap
  · refine ⟨1,one_pos,?_⟩
    intro F geo B two model
    exact (fits (dimension ▸ (determinantSection_effectiveRank model) ▸ effective_le_variables (geometric F))).elim
  have positive : 0 < m := by split at dimension <;> omega
  let _ : Nonempty (Fin n) := ⟨⟨0,positive.trans_le fits⟩⟩
  obtain ⟨C,_,b,p,rows⟩ := localRows
  exact determinantSection_projectiveOfIntegral K n r (fun A hA ↦
    determinantSection_integralBox good budget difference K n r b p A C hA _
      (quotientFrequency_quarterExponent fits table exps) rows)

/-- The rank-two and rank-three trace sections require the same local
coset estimate. The implied projective constant is uniform in the cubic. -/
theorem determinantTraceSection_sharp (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (cosets : Claim.determinantCosets)
    (K : Type) [Field K] [NumberField K] (n r : ℕ) (kind : r=2 ∨ r=3) :
    sharp K n (fun F _ ↦ determinantSection (geometric F) r) := by
  apply determinantSection_sharpOfRows good budget difference K n r 8 (ite_eq_right (by omega))
    determinantSectionTable determinant_quarterExponents.1
  obtain ⟨C,cp,b,p,rows⟩ := determinantSection_nonvertexRows cosets n
  refine ⟨C,cp,b,p,?_⟩
  intro k _ _ char G ψ geo nt model
  exact rows k char G ψ geo nt (kind.elim (fun eq ↦ Or.inl (eq ▸ model)) (fun eq ↦ Or.inr (eq ▸ model)))

/-- The three matrix models in `Claim.determinantAndSections`, with one projective
constant chosen before the form, its vertex, and the height. -/
theorem determinantAndSections_of_correlation (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (descent : Claim.formsOfDeterminant) (estimate : Claim.matrixCorrelation)
    (cosets : Claim.determinantCosets) : Claim.determinantAndSections := by
  intro K _ _ n
  obtain ⟨c,hc,full⟩ := determinantSection_sharpOfRows good budget difference K n 0 9 (ite_eq_left rfl)
    determinantMatrixTable determinant_quarterExponents.2 (determinantMatrix_nonvertexRows descent estimate n)
  obtain ⟨u,_,two⟩ := determinantTraceSection_sharp good budget difference cosets K n 2 (Or.inl rfl)
  obtain ⟨v,_,three⟩ := determinantTraceSection_sharp good budget difference cosets K n 3 (Or.inr rfl)
  let M := max c (max u v)
  refine ⟨M,hc.trans_le (le_max_left ..),?_⟩
  intro F geo B large model
  have pos := Real.rpow_nonneg (by linarith : 0 ≤ B) ((n:ℝ)-2+0)
  rcases model with det | row | row
  · exact (full F geo B large ((determinantSection_zeroNormal _).mpr det)).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) pos)
  · exact (two F geo B large row).weaken (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) pos)
  · exact (three F geo B large row).weaken (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) pos)

end DimensionGrowth
