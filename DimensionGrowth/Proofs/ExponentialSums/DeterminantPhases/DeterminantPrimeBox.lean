/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimTwoPrimeBox
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOriginalDiagonal
import DimensionGrowth.Proofs.Fourier.ScalarDilation.CenteredScalarPieces
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCorrelationDiagonal
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockIntegralSieve
import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.MaskedTensorCutoff
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The two-prime estimate of the determinant and hyperplane-section counts for the actual integral box.
The determinant model, rank and nonvertex row table are all tested on
the same large-prime reduction. -/

public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- A row table on the original nonvertex shifts at scale θ gives
the sharp integral estimate. The diagonal and the vertex displacements
are absorbed simultaneously using the same finite shift set at both
applications of Cauchy--Schwarz. -/
theorem scaledTable_goodPrimeBox (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n b : ℕ) (C : ℝ) (table : List (ℝ × ℕ)) (θ : ℝ) (tpos : 0<θ) (tsmall : θ<1)
    (exps : ∀ a∈table,(1+θ)*a.1-θ*a.2≤(n:ℝ)-3-θ) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (P Q : Ideal (𝓞 K)),
      P∈primeDyad K (B^(1-θ)) → ∀ (big : Q∈primeDyad K (B^(1+θ))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      let G := map (Ideal.Quotient.mk Q) F
      2≤θ*(effective G:ℝ) →
      (∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
        ∃ V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ, rows V table b C ∧
          ∀ h∉vertex G,∀ l, ‖correlationFT ψ (centered G Set.univ) h l‖ ≤ ‖V (Fin.append h l)‖) →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  by_cases hn : 2 ≤ n
  swap
  · refine ⟨1,one_pos,0,?_⟩
    intro B _ P Q small big apart
    let : Q.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field Q
    intro F hom nz G rank
    have re : (effective G:ℝ) ≤ n := by exact_mod_cast effective_le_variables G
    have nr : (n:ℝ) ≤ 1 := by exact_mod_cast (show n≤1 by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr tsmall.le) (Nat.cast_nonneg (α:=ℝ) (effective G))]
  obtain ⟨c,cp,B₀,box⟩ := scaledMaskedTable_goodPrimeBox budget difference K n n b hn C table θ tpos tsmall exps
  refine ⟨c,cp,B₀,?_⟩
  intro B high P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro F hom nz G rank localRows
  have empty : complexity (∅ : Set (Vec (Alg (𝓞 K ⧸ Q)) n)) n :=
    ⟨le_rfl,[],by simp,by simp,by ext; simp⟩
  apply box B high P Q small big apart F hom nz rank ∅ empty (Or.inl rfl)
  intro inst ψ nt
  obtain ⟨V,tableV,bound⟩ := localRows ψ nt
  refine ⟨V,tableV,fun h away l ↦ ?_⟩
  have openSet : {y : Vec (𝓞 K ⧸ Q) n | ¬geomGrid (∅ : Set _) y}=Set.univ := by
    ext; simp [geomGrid]
  rw [openSet,←centeredCorrelation_scalarSplit ψ nt]
  exact bound h away l

/-- A quarter-scale row table on the original nonvertex shifts gives
the sharp integral estimate. The diagonal and the vertex displacements
are absorbed simultaneously using the same finite shift set at both
applications of Cauchy--Schwarz. -/
theorem quarterTable_goodPrimeBox (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n b : ℕ) (C : ℝ) (table : List (ℝ × ℕ))
    (exps : ∀ a∈table,(1+(1:ℝ)/4)*a.1-(1/4)*a.2≤(n:ℝ)-3-1/4) :
    ∃ c > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (P Q : Ideal (𝓞 K)),
      P∈primeDyad K (B^(1-(1:ℝ)/4)) → ∀ (big : Q∈primeDyad K (B^(1+(1:ℝ)/4))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      let G := map (Ideal.Quotient.mk Q) F
      8≤effective G →
      (∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
        ∃ V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ, rows V table b C ∧
          ∀ h∉vertex G,∀ l, ‖correlationFT ψ (centered G Set.univ) h l‖ ≤ ‖V (Fin.append h l)‖) →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  obtain ⟨c,cp,B₀,use⟩ := scaledTable_goodPrimeBox budget difference K n b C table (1/4) (by norm_num) (by norm_num) exps
  refine ⟨c,cp,B₀,?_⟩
  intro B high P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro F hom nz G rank
  have size : (8:ℝ)≤effective G := by exact_mod_cast rank
  exact use B high P Q small big apart F hom nz (by change 2≤(1/4:ℝ)*(effective G:ℝ); linarith)

/-- The original matrix-specific interface follows in particular. -/
theorem determinant_goodPrimeBox (_weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (s b : ℕ) (C : ℝ) (table : List (ℝ × ℕ))
    (exps : ∀ a∈table,(1+(1:ℝ)/4)*a.1-(1/4)*a.2≤(4+(s+1):ℕ)-3-(1/4:ℝ)) :
    let n := 4+(s+1)
    ∃ c > (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (P Q : Ideal (𝓞 K)),
      P∈primeDyad K (B^(1-(1:ℝ)/4)) → ∀ (big : Q∈primeDyad K (B^(1+(1:ℝ)/4))), P≠Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      p₀<ringChar (𝓞 K ⧸ Q) → ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      let G := map (Ideal.Quotient.mk Q) F
      detHigh (geometric G) → 8≤effective G →
      (∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
        ∃ V : Vec (𝓞 K ⧸ Q) (n+n) → ℂ, rows V table b C ∧
          ∀ h∉vertex G,∀ l, ‖correlationFT ψ (centered G Set.univ) h l‖ ≤ ‖V (Fin.append h l)‖) →
      CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  intro n
  obtain ⟨c,cp,B₀,box⟩ := quarterTable_goodPrimeBox budget difference K n b C table exps
  refine ⟨c,cp,0,B₀,?_⟩
  intro B high P Q small big distinct _ F hom nz G _ rank localRows
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  apply box B high P Q small big distinct F hom nz rank
  intro _ ψ nt
  exact localRows ψ nt

end DimensionGrowth
