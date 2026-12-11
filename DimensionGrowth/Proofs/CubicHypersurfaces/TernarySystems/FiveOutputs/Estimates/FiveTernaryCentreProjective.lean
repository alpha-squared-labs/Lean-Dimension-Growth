/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThree
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwo
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient

/-! A rank-specific good-prime transfer in all vertex dimensions. The
rank-three branch uses only unconditioned character sums and original
number-field lattice estimates, for all coefficient heights. -/

public noncomputable section
open MvPolynomial NumberField
namespace DimensionGrowth

/-- A common arithmetic transfer for any specializable class of five-output
presentations. The finite-field count uses the effective quotient of the
same geometric system, in every original vertex dimension. -/
theorem fiveTernary_projective_of_systemRows (P : (k : Type) → [Field k] → NormalForms k 3 5 → Prop)
    {T : List (ℝ × ℕ)} (cost : ∀ a∈T,5*a.1-a.2≤19)
    (table : EightModelRowsOn (fun k _ G ↦ geomNormal G 3 5 (P (Alg k))) T)
    (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget) (diff : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n : ℕ)
    (certificate : ∃ D : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → geomNormal g 3 5 (P (Alg K)) →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧ ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),
        ρ z≠0 → geoForm 3 (map ρ F) ∧ geomNormal (map ρ F) 3 5 (P (Alg l))) :
    sharp K n (fun F _ ↦ geomNormal F 3 5 (P (Alg K))) := by
  let model (k : Type) [Field k] (m : ℕ) (F : Poly k m) := geomNormal F 3 5 (P (Alg k))
  have included (k : Type) [Field k] (m : ℕ) (F : Poly k m) : model k m F → eightEffectiveModel F := by
    rintro ⟨N,present,_⟩
    exact Or.inr ⟨N,present,trivial⟩
  have quotient (k : Type) [Field k] [Fintype k] (m : ℕ) (F : Poly k m) (char : 3<ringChar k)
      (geo : geoForm 3 F) (present : model k m F) : effective F=8 ∧
      ∃ (G : Poly k 8) (L : Vec k m →ₗ[k] Vec k 8), Function.Surjective L ∧ F=linearPullback L G ∧
        geoForm 3 G ∧ model k 8 G := by
    let : NeZero (2:Alg k) := ⟨by simpa only [←map_ofNat (algebraMap k (Alg k)),map_ne_zero] using
      (Ring.two_ne_zero (R:=k) (by omega))⟩
    exact normalForms_residueQuotient _ (fun M W _ form hom ↦ (fiveTernary_oppositeGeometry M W hom form).1) char geo present
  obtain ⟨p,z,b,C,cp,rows⟩ := table
  have ordinary : EightVariableNonoppositeRows model :=
    ⟨p,z,b,T,C,cp,cost,fun k _ _ F large geo present ↦ rows k F large geo.1 present⟩
  obtain ⟨c,pos,p₀,B₀,box⟩ := eightModel_box_of_familyRows budget diff model included quotient ordinary K n
  apply sharp_of_scaledIntegralBoxes K n (model K n) (fun geo na present ↦ geomNormal_cubic_scale geo.1 na present)
  exact cubicIntegralBox_of_residueEstimate good K n p₀ (fun k _ G ↦ model k n G) (3/4) (5/4)
    (by norm_num) (by norm_num) certificate ⟨c,pos,B₀,box⟩

/-- It suffices to prove the nonopposite rows for the given centre rank:
this rank survives both the effective quotient and good specialization. -/
theorem fiveTernary_projective_of_rankRows (r : ℕ) (positive : 0<r) {T : List (ℝ × ℕ)}
    (cost : ∀ a∈T,5*a.1-a.2≤19)
    (table : EightModelRowsOn (fun _ _ G ↦ geomNormal G 3 5 (ternaryProjectionRank r)) T)
    (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget) (diff : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 3 5 (ternaryProjectionRank r)) :=
  fiveTernary_projective_of_systemRows (fun _ _ ↦ ternaryProjectionRank r) cost table good budget diff K n
    (fiveTernary_centreRankCertificate K n r positive)

/-- Sharp projective counting for a full-rank projection of five ternary
quadrics over each fixed number field. The geometric frame and its rank
witness need not be rational over the number field. -/
theorem fiveTernary_rankThree_projective (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (diff : Claim.twoPrimeDifference) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 3 5 ternaryFullRankCentre) := by
  apply fiveTernary_projective_of_rankRows 3 (by decide) fiveRankThreeNonopposite_quarter _ good budget diff K n
  obtain ⟨b,C,cp,rows⟩ := fiveTernary_rankThree_deletedRows
  exact ⟨0,8,b,C,cp.le,fun k _ _ F large ↦ rows k F large⟩

/-- A rank-two centre gives the sharp bound on every original height box,
including centres whose binary form is nonsplit at the chosen prime. -/
theorem fiveTernary_rankTwo_projective (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (diff : Claim.twoPrimeDifference) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 3 5 (ternaryProjectionRank 2)) := by
  apply fiveTernary_projective_of_rankRows 2 (by decide) fiveTernaryNonopposite_quarter _ good budget diff K n
  obtain ⟨b,C,cp,rows⟩ := fiveTernary_rankTwo_deletedRows
  exact ⟨0,8,b,C,cp.le,fun k _ _ F large ↦ rows k F large⟩

end DimensionGrowth
