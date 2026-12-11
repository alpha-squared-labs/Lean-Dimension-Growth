/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixRows
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantResidueQuotient
import all DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! The nine-variable full-determinant table at every nonvertex shift
in the original residue coordinates, with arbitrary vector vertex. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem determinantMatrix_nonvertexRows (descent : Claim.formsOfDeterminant) (estimate : Claim.matrixCorrelation) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k n) (ψ : AddChar k ℂ), geoForm 3 F → ψ≠1 → determinantSection (geometric F) 0 →
        ∃ Z : Vec k (n+n) → ℂ, rows Z (quotientFrequencyTable (n-9) determinantMatrixTable) b C ∧
          ∀ h ∉ vertex F, ∀ l, ‖correlationFT ψ (centered F Set.univ) h l‖≤‖Z (Fin.append h l)‖ := by
  obtain ⟨C,pos,b,p,rows⟩ := determinantMatrix_originalRows descent estimate n
  refine ⟨C,pos,b,max 3 p,?_⟩
  intro k _ _ large F ψ geo nt model
  have full : effective F=9 := (effective_baseChange (E:=Alg k) F).symm.trans
    ((determinantSection_effectiveRank model).trans (ite_eq_left rfl))
  obtain ⟨G,L,J,split,eq,_,geoG⟩ := residueCubic_effectiveQuotient ((le_max_left ..).trans_lt large) geo full
  have onto : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have orig : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have modelG := (determinantSection_zeroNormal _).mp
    (determinantSection_surjectiveQuotient P (geometricQuotient_surjective L onto) orig model)
  let Z (z : Vec k (n+n)) := if L (front z)=0 then 0 else correlationFT ψ (centered F Set.univ) (front z) (back z)
  refine ⟨Z,?_,?_⟩
  · simpa only [Z,eq] using rows k ((le_max_right ..).trans_lt large) L onto G ψ geoG.1 nt modelG
  intro h outside l
  have nz : L h≠0 := fun hit ↦ outside (eq ▸ kernel_in_vertex L G hit)
  simp only [Z,show front (Fin.append h l)=h from funext (Fin.append_left h l),
    show back (Fin.append h l)=l from funext (Fin.append_right h l),nz,ite_false,le_refl]

end DimensionGrowth
