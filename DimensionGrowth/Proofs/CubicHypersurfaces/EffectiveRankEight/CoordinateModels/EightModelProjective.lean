/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelNonoppositeReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantProjectiveCount
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization

/-! From the masked eight-variable nonopposite sum in the eight-variable endpoint estimates to
the sharp projective estimate with any vertex over each fixed number field. -/

public noncomputable section
open NumberField MvPolynomial
namespace DimensionGrowth

/-- Every allowed reduction keeps the cubic geometrically integral and in
one of the same two families, including ternary outputs with a base point. -/
theorem eightModel_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ i, integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → eightEffectiveModel g →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ T^D ∧ ∀ (l : Type) [Field l]
        (ρ : 𝓞 K →+* l), ρ z≠0 → geoForm 3 (map ρ F) ∧ eightEffectiveModel (map ρ F) := by
  obtain ⟨A,det⟩ := determinantSection_reductionCertificate K n 1
  obtain ⟨D,five⟩ := normalPresentation_reductionCertificate K n 3 5
  refine ⟨max A D,?_⟩
  intro F T big hom width g geo model
  have one : 1 ≤ T := by linarith
  rcases model with first | ⟨M,present,_⟩
  · obtain ⟨z,nz,sz,keep⟩ := det F T big hom width geo first
    refine ⟨z,nz,sz.trans (pow_le_pow_right₀ one (le_max_left ..)),?_⟩
    intro l _ ρ ne
    exact ⟨(keep l ρ ne).1,Or.inl (keep l ρ ne).2.2⟩
  · obtain ⟨z,nz,sz,keep⟩ := five F T big hom width geo M present
    refine ⟨z,nz,sz.trans (pow_le_pow_right₀ one (le_max_right ..)),?_⟩
    intro l _ ρ ne
    obtain ⟨integral,_,N,frame,_⟩ := keep l ρ ne
    exact ⟨integral,Or.inr ⟨N,frame,trivial⟩⟩

/-- The two-prime box estimate on the eight-variable models in the original coordinates. -/
@[expose] def EightModelPrimeBox (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop :=
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ P Q : Ideal (𝓞 K),
      P ∈ primeDyad K (B^(3/4:ℝ)) → ∀ (big : Q ∈ primeDyad K (B^(5/4:ℝ))), P ≠ Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p < ringChar (𝓞 K ⧸ Q) → let G := map (Ideal.Quotient.mk Q) F
      geoForm 3 G → eightEffectiveModel G →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2))

theorem eightModel_sharp_of_residueBoxes (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (boxes : EightModelPrimeBox K n) :
    sharp K n (fun F _ ↦ eightEffectiveModel F) := by
  obtain ⟨c,pos,p,B₀,box⟩ := boxes
  apply sharp_of_scaledIntegralBoxes K n eightEffectiveModel
  · intro F a geo nz model
    rcases model with det | five
    · left
      have eq : geometric (a • F) = (algebraMap K (Alg K) a) • geometric F := by
        simp only [geometric,smul_eq_C_mul,map_mul,map_C]
      rw [eq]
      exact determinantSection_scale ((map_ne_zero _).mpr nz) det
    · exact Or.inr (geomNormal_cubic_scale geo.1 nz five)
  exact cubicIntegralBox_of_residueEstimate good K n p (fun _ _ G ↦ eightEffectiveModel G)
    (3/4) (5/4) (by norm_num) (by norm_num) (eightModel_reductionCertificate K n) ⟨c,pos,B₀,box⟩


theorem eightModel_sharp_of_nonopposite (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (ordinary : EightModelNonoppositeRows) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ eightEffectiveModel F) :=
  eightModel_sharp_of_residueBoxes good K n (eightModel_box_of_nonopposite budget difference ordinary K n)

end DimensionGrowth
