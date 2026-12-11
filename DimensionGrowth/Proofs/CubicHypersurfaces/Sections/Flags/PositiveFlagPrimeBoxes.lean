/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagProjectiveBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagLocalPrime
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool

/-! The short-plane alternative and the two actual primes in the quadric-span count in effective
rank at least ten. The support dilation is chosen after the finite-field row complexity but before
the prime selection. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- A small prime for differencing, including nonvanishing of the
polynomial used in the occupied-translate count. -/
theorem positiveFlag_smallPrime (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ F : Poly (𝓞 K) n,
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → largeCoefficients f (A*B^(19/25:ℝ)) →
      ∃ I ∈ primeDyad K (B^(4/5:ℝ)), I.absNorm.Prime ∧ map (Ideal.Quotient.mk I) F ≠ 0 := by
  obtain ⟨a,ha,certificate⟩ := shiftCubic_reductionCertificate K n A
  obtain ⟨B₁,primes⟩ := exists_good_prime K numberFieldPrimeEstimates a (4/5) ha (by norm_num)
  refine ⟨max 2 B₁,?_⟩
  intro B high F f geo coeff
  obtain ⟨two,big⟩ := max_le_iff.mp high
  obtain ⟨t,nt,size,good⟩ := certificate B two F geo coeff
  have ht : ∀ u ∈ ({t} : Finset (𝓞 K)), u ≠ 0 ∧ |(Algebra.norm ℚ (u:K):ℚ)| ≤ B^a := by
    intro u hu
    rw [Finset.mem_singleton] at hu
    subst u
    exact ⟨nt,absNorm_span_eq_abs_fieldNorm (K:=K) t ▸ size⟩
  obtain ⟨I,small,prime,keep⟩ := primes B big {t} (B^(4/5:ℝ)) (by simpa using ha) le_rfl ht
  let : I.IsMaximal := small.2.1.isMaximal small.1
  let _ := Ideal.Quotient.field I
  have irreducible := (good (𝓞 K ⧸ I) (Ideal.Quotient.mk I)
    (fun zero ↦ keep _ (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp zero))).2
  exact ⟨I,small,prime,fun h ↦ irreducible.ne_zero (by simp [geometric,h])⟩

/-- The estimate using two short directions works on the original integral box with the original
projective coefficient height, even when the prime selection uses a different constant for its two
short directions. -/
theorem positiveFlag_shortPlaneBox (pair : Claim.twoShortDirections)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A C η : ℝ) (hc : 1 ≤ C) (pos : 0 < η) :
    ∃ c > (0:ℝ), ∀ (s : ℕ) (B : ℝ) (Q : Poly (𝓞 K) n) (H : Submodule K (Vec K n)),
      2 ≤ B → PositiveFlagBox Q H s B A →
      let g := map (algebraMap (𝓞 K) K) Q
      let E := sectionVertexSpace g H
      shortFree g B → ∀ U : Submodule K (Vec K n), U ≤ E → finrank K U=2 →
        relMinimum U 1*relMinimum U 2 ≤ C*B → Real.sqrt (relMinimum U 1)*relMinimum U 2 ≤ C*Real.sqrt B →
        relMinimum U 2 ≤ C*B → CardBound (zeroBox g B) (c*B^((n:ℝ)-2+η)) := by
  obtain ⟨c,cp,count⟩ := pair K n C η hc pos
  refine ⟨c,cp,?_⟩
  intro s B Q H big data g E free U inside dim product mixed outer
  have normal : ¬singularCodim g 1 := by
    rintro ⟨u,hu,du⟩
    obtain ⟨v,hv,dv⟩ := data.cod
    have eq : u=v := by exact_mod_cast hu.symm.trans hv
    omega
  have cap : coeffHeight g ≤ C*B^C := data.low.trans <|
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (19/25:ℝ) ≤ C)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hc)
  have dimE := data.vertexDimension
  exact count g H E U B data.geo normal big cap data.invariant (by dsimp only [E,g]; omega) free
    inside dim product mixed outer

/-- What reaches the analytic estimate after `Claim.twoShortDirections`. All conditions on
the large prime concern the same ideal, including the prescribed support
dilation, the reduced section vertex and the original-frequency table. -/
structure PositiveFlagPrimeBox {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (B A W C Cₗ : ℝ) (b p₀ : ℕ)
    (I J : Ideal (𝓞 K)) : Prop where
  small : I ∈ primeDyad K (B^(4/5:ℝ))
  degreeOne : I.absNorm.Prime
  polynomial : map (Ideal.Quotient.mk I) F ≠ 0
  large : J ∈ primeDyad K (B^(6/5:ℝ))
  distinct : J ≠ I
  raw : shiftBoxCongruences F J W B C
  shifts : let E := sectionVertexSpace (map (algebraMap (𝓞 K) K) F) H
           shiftPrimeEstimates F E B A C I J
  noShortPlane : let E := sectionVertexSpace (map (algebraMap (𝓞 K) K) F) H
                 ¬ ∃ U ≤ E, finrank K U=2 ∧ relMinimum U 1*relMinimum U 2 ≤ C*B ∧
                   Real.sqrt (relMinimum U 1)*relMinimum U 2 ≤ C*Real.sqrt B ∧ relMinimum U 2 ≤ C*B
  reduction : positiveFlagReductionAt F H p₀ J
  geometry : positiveFlagGeometryAt F H J
  vertex : sectionVertexReductionAt F H J
  rows : positiveFlagLocalRowsAt F H J Cₗ b

/-- The remaining box estimate is needed only with few true shifts and
after both primes have been chosen. All constants precede the equation. -/
theorem largeQuadricSpan_of_primeBoxes (ind : Claim.fixedFamilyInduction) (strong : Claim.strongCoefficientCutoff)
    (flags : Claim.descendedQuadricFlag) (sectionBound : Claim.invariantVertexSmallHeight)
    (select : Claim.onePrimeForShifts) (rows : Claim.quadricLocalRows) (pair : Claim.twoShortDirections)
    (remaining : ∀ (K : Type) [Field K] [NumberField K] (n s : ℕ), 10 ≤ s → s ≤ n →
      ∀ A ≥ (1:ℝ), ∀ (Cₗ : ℝ) (b : ℕ), ∃ W ≥ (1:ℝ), ∃ p₀ : ℕ, ∀ C ≥ (1:ℝ), ∃ R ≥ (1:ℝ),
        ∀ η > (0:ℝ), ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2 ≤ B →
          ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)), PositiveFlagBox F H s B A →
            let g := map (algebraMap (𝓞 K) K) F
            shortFree g (R*B) → ∀ I J, PositiveFlagPrimeBox F H B A W C Cₗ b p₀ I J →
              CardBound (zeroBox g B) (c*B^((n:ℝ)-2+η))) : Claim.largeQuadricSpan := by
  apply largeQuadricSpan_of_fixedPositiveFlags ind strong flags sectionBound
  intro K _ _ n s hs fit
  apply positiveFlag_projective_of_integral flags K n s hs fit
  intro A hA
  obtain ⟨Cₗ,b,p,localRows⟩ := positiveFlagLocalRows_of_rank rows n s hs
  obtain ⟨W,outer,p₀,choose⟩ := remaining K n s hs fit A hA Cₗ b
  obtain ⟨C,B₁,hC,primes⟩ := positiveFlagVertex_of_shiftPrime select K n (by omega) A W hA outer (max p p₀) 0
  obtain ⟨B₂,smallPrime⟩ := positiveFlag_smallPrime K n A
  obtain ⟨R,hR,regular⟩ := choose C hC
  refine ⟨R,hR,?_⟩
  intro η pos
  obtain ⟨c,cp,B₃,count⟩ := regular η pos
  obtain ⟨d,dp,short⟩ := positiveFlag_shortPlaneBox pair K n (hs.trans fit) A C η hC pos
  refine ⟨max c d,cp.trans_le (le_max_left ..),max (max B₁ B₂) B₃,?_⟩
  intro B high two F H data g free
  obtain ⟨big,h₃⟩ := max_le_iff.mp high
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp big
  obtain ⟨I,small,degreeOne,poly⟩ := smallPrime B h₂ F data.geo data.coeff
  let E := sectionVertexSpace g H
  obtain ⟨J,large,neq,_,raw,shift,retain,geometry,vertex⟩ := primes F H B h₁ data.geo
    (data.rank ▸ (by omega : 8 ≤ s)) data.cod data.coeff data.invariant.1
    ((le_max_left ..).trans data.heights) ((le_max_right ..).trans data.heights) data.positiveFlag
    I small 1 one_ne_zero (by simp)
  have keep {q : ℕ} (le : q ≤ max p p₀) : positiveFlagReductionAt F H q J := by
    intro k _ φ res
    obtain ⟨char,rest⟩ := retain k φ res
    exact ⟨le.trans_lt char,rest⟩
  have power := Real.rpow_nonneg (show 0 ≤ B by linarith) ((n:ℝ)-2+η)
  by_cases plane : ∃ U ≤ E, finrank K U=2 ∧ relMinimum U 1*relMinimum U 2 ≤ C*B ∧
      Real.sqrt (relMinimum U 1)*relMinimum U 2 ≤ C*Real.sqrt B ∧ relMinimum U 2 ≤ C*B
  · obtain ⟨U,sub,dim,pr,mix,width⟩ := plane
    have inc : B ≤ R*B := le_mul_of_one_le_left (by linarith) hR
    have none : shortFree g B := fun v hv ↦ free v ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans inc⟩
    exact (short s B F H two data none U sub dim pr mix width).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) power)
  · have table := localRows K F H J data.rank (keep (le_max_left ..)) geometry vertex
    exact (count B h₃ two F H data free I J
      ⟨small,degreeOne,poly,large,neq,raw,shift,plane,keep (le_max_right ..),geometry,vertex,table⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_left ..) power)

end DimensionGrowth
