/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelJointOpenRows
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScaleSinglePairBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelProjective
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryReduction

/-! The sharp count for ternary quadratic systems and rank-one determinant sections via estimates
at single and paired endpoints. The diagonal and nonvertex rows retain the very same deleted
zero-output set.

For the comparison using the Kloosterman sheaf at a rank-one centre, see N. M. Katz, *Gauss sums,
Kloosterman sums, and monodromy groups* (1988), Theorem 4.1.1, Corollary 4.1.2 and §7.4.1. For the
compact weight bound in that argument, see P. Deligne, *La conjecture de Weil. II* (1980),
Corollary 3.3.4. -/

public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier

/-- Two good primes and the original integral box for an eight-effective
family. The large prime retains the chosen geometric model. -/
@[expose] def EightVariableFamilyPrimeBox
    (family : (k : Type) → [Field k] → (m : ℕ) → Poly k m → Prop)
    (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop :=
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ P Q : Ideal (𝓞 K),
      P ∈ primeDyad K (B^(3/4:ℝ)) → ∀ (big : Q ∈ primeDyad K (B^(5/4:ℝ))), P ≠ Q →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 → map (Ideal.Quotient.mk P) F≠0 →
      p < ringChar (𝓞 K ⧸ Q) → let G := map (Ideal.Quotient.mk Q) F
      geoForm 3 G → family _ n G →
        CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2))

/-- Lift the joint single and nonopposite estimates from the effective
quotient to the original box and add the original opposite-scalar table. -/
theorem eightVariable_box_of_jointOpenEndpoints
    (family : (k : Type) → [Field k] → (m : ℕ) → Poly k m → Prop)
    (quotient : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (G : Poly k m), 3<ringChar k → geoForm 3 G →
      family k m G → effective G=8 ∧ ∃ (E : Poly k 8) (L : Vec k m →ₗ[k] Vec k 8), Function.Surjective L ∧
        G=linearPullback L E ∧ geoForm 3 E ∧ family k 8 E)
    (T : List (ℝ × ℕ)) (test : ∀ a∈T,5*a.1-a.2≤19)
    (p b : ℕ) (C : ℝ) (cp : 0<C)
    (rows₀ : ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8), max 3 p<ringChar k →
      F.IsHomogeneous 3 → family k 8 F → ∃ Z : Set (Vec (Alg k) 8), complexity Z 17 ∧ codimAtLeast Z 2 ∧
      ∀ ψ : AddChar k ℂ, ψ≠1 →
        (∀ l, ‖singleFT ψ (centered F {x | ¬geomGrid Z x}) l‖≤C*residueSize k^5) ∧
        rows (fun v : Vec k (8+8) ↦ if front v=0 then 0 else scalarPiece ψ F {x | ¬geomGrid Z x}
          (fun _ _ a r ↦ a*r*(a+r)≠0) (front v) (back v)) T b C)
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n b₂ : ℕ)
    (opposite : ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      3<ringChar k → geoForm 3 F → ψ≠1 → family k n F →
      rows (fun v : Vec k (n+n) ↦ if front v∈vertex F then 0 else scalarPiece ψ F Set.univ
        (fun _ _ a r ↦ r≠0 ∧ a= -r) (front v) (back v))
        (quotientFrequencyTable (n-8) (oppositeRankTable 8 eightVariableOppositeCost)) b₂ 2) :
    EightVariableFamilyPrimeBox family K n := by
  by_cases enough : 8 ≤ n
  swap
  · refine ⟨1,one_pos,3,0,?_⟩
    intro B high P Q small big apart
    let : Q.IsMaximal := big.2.1.isMaximal big.1
    let _ := Ideal.Quotient.field Q
    let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
    let _ := Fintype.ofFinite (𝓞 K ⧸ Q)
    intro F hom nz chr G geo model
    have rank := (quotient _ n G chr geo model).1
    exact (enough (rank ▸ effective_le_variables G)).elim
  obtain ⟨b₁,lift⟩ := scalarPiece_nonzeroQuotientRows 8 n b
  let A := quotientFrequencyTable (n-8) T
  let D := quotientFrequencyTable (n-8) (oppositeRankTable 8 eightVariableOppositeCost)
  have exps : ∀ a∈A++D, (1+(1:ℝ)/4)*a.1-(1/4)*a.2 ≤ (n:ℝ)-3-1/4 := by
    intro a ha
    rcases List.mem_append.mp ha with first | second
    · exact quotientFrequency_quarterExponent enough _ (fun q hq ↦ (test q hq).trans_eq (by norm_num)) a first
    · exact quotientFrequency_quarterExponent enough _ (fun q hq ↦ (eightVariableOpposite_quarter q hq).trans_eq (by norm_num)) a second
  obtain ⟨c,pos,B₀,box⟩ := quarterScale_box_of_singleAndPair budget difference K n 8 (n+17) (b₁+b₂)
    (by decide) (by decide) enough (C+2) (A++D) exps
  refine ⟨c,pos,max 3 p,B₀,?_⟩
  intro B high P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let fieldSize := Fintype.ofFinite (𝓞 K ⧸ Q)
  let := fieldSize
  intro F hom nz chr G geo model
  let k := 𝓞 K ⧸ Q
  have large : 3 < ringChar k := (le_max_left ..).trans_lt chr
  obtain ⟨rank,g,L,onto,eq,geom,presentation⟩ := quotient _ n G large geo model
  obtain ⟨Z,cx,cod,ordinaryZ⟩ := rows₀ k g chr geom.1 presentation
  let U := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let bad := U ⁻¹' Z
  let S := {x : Vec k 8 | ¬geomGrid Z x}
  have mask : {y : Vec k n | ¬geomGrid bad y} = L ⁻¹' S := by
    ext x
    change (¬U (extendVec (algebraMap k (Alg k)) x)∈Z) ↔ ¬extendVec (algebraMap k (Alg k)) (L x)∈Z
    rw [geometricQuotient_extendVec]
  have cost : complexity bad (n+17) := complexity_linearPullback U cx
  have dim := codimAtLeast_surjectivePreimage U (geometricQuotient_surjective L onto) cod
  apply box B high P Q small big apart F hom nz rank bad cost dim g L S onto eq mask
  intro inst ψ nt
  have instEq : inst=fieldSize := Subsingleton.elim .. 
  subst inst
  obtain ⟨single,ordinary⟩ := ordinaryZ ψ nt
  refine ⟨fun l ↦ (single l).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (Nat.cast_nonneg _) _)),?_⟩
  have vtx := surjectiveQuotient_vertex_of_effective L onto g eq rank
  let J (v : Vec k (n+n)) := if front v∈vertex G then 0 else
    scalarPiece ψ G {y | ¬geomGrid bad y} (fun _ _ a r ↦ a*r*(a+r)≠0) (front v) (back v)
  let O (v : Vec k (n+n)) := if front v∈vertex G then 0 else
    scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a = -r) (front v) (back v)
  have first : rows J A b₁ C := by
    dsimp only [J]
    rw [mask,vtx,eq]
    simpa only [SetLike.mem_coe,LinearMap.mem_ker] using
      lift k L onto ψ nt g S (fun _ _ a r ↦ a*r*(a+r)≠0) C T cp.le ordinary
  have second : rows O D b₂ 2 := opposite k G ψ large geo nt model
  refine ⟨fun v ↦ J v+O v, rows_add cp.le (by norm_num) first second,?_⟩
  intro h away l
  have nonvertex : h ∉ vertex G := away
  simp only [J,O,show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),nonvertex,ite_false]
  exact le_rfl

theorem eightModel_box_of_jointOpenEndpoints (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι))
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    EightModelPrimeBox K n := by
  obtain ⟨p,b,C,cp,data⟩ := eightModel_jointOpenRows base ι orth fourier
  obtain ⟨b₂,opposite⟩ := eightModel_originalOppositeRows n
  apply eightVariable_box_of_jointOpenEndpoints (fun _ _ _ G ↦ eightEffectiveModel G)
    (fun _ _ _ _ _ ↦ eightModel_residueQuotient) _ _ p b C cp data budget difference K n b₂ opposite
  intro a ha
  exact (List.mem_append.mp ha).elim (segreNonopposite_quarter a) (fiveTernaryNonopposite_quarter a)

/-- The full projective `Claim.ternaryQuadricsOrRankOneSection` bound, including every original vertex. -/
theorem ternaryQuadricsOrRankOneSection_of_jointOpenEndpoints (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι))
    (six : Claim.sixIndependentTernaryQuadrics) (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (difference : Claim.twoPrimeDifference) :
    Claim.ternaryQuadricsOrRankOneSection := by
  apply ternaryQuadricsOrRankOneSection_of_fiveAndRankOne six
  intro K _ _ n
  exact eightModel_sharp_of_residueBoxes good K n
    (eightModel_box_of_jointOpenEndpoints base ι orth fourier budget difference K n)

end DimensionGrowth
