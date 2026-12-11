/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollDisplacements
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollResidueRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricOpposite
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal

/-! All opposite-scalar rows in the original residue field of a cubic
scroll presentation, with every original vertex restored. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
open ExceptionalFour (allOppositeTable)

theorem allOppositeRows (n : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n) (ψ : AddChar k ℂ),3<ringChar k → geoForm 3 F → singularCodim F 3 →
    geomNormal F 4 4 NormalForms.singleLineCubicImage → ψ≠1 →
    rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
      (quotientFrequencyTable (n-8) allOppositeTable) b 2 := by
  obtain ⟨a,eight⟩ := eightVariable_oppositeRows
  obtain ⟨b,lift⟩ := scalarPiece_quotientRows 8 n (max 34 a)
  refine ⟨b,?_⟩
  intro k _ _ F ψ char geo cod model nt
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun z ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp z))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  obtain ⟨_,G,L,onto,eq,gg,shape⟩ := residueQuotient _ char geo cod model
  have eff := (residueQuotient _ char gg ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod) shape).1
  obtain ⟨M,present,cubic⟩ := shape
  obtain ⟨small,mid⟩ := displacementRanks (geometric G) (gg.1.map _) M present cubic
  have base := SingleLineRankOneQuadric.includeZero G ψ nt (eight k G ψ gg.1 eff nt (by omega) small mid)
  rw [eq]
  simpa only [Set.preimage_univ] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) base

end DimensionGrowth.SingleLineCubicScroll
