/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoDisplacements
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricOpposite
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal

/-! Full opposite-scalar rows and the geometric codimension of the
original Hessian mask, after restoring every original vertex. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling
open ExceptionalFour (allOppositeTable)

theorem rankTwo_deleted_codim {k : Type} [Field k] [Fintype k] {n : ℕ}
    {F : Poly k n} (char : 3<ringChar k) (geo : geoForm 3 F) (cod : singularCodim F 3)
    (model : rankTwoPresentation (geometric F)) : codimAtLeast {h | (hessian (geometric F) h).rank<6} 2 := by
  have two : ringChar k≠2 := by omega
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero two)⟩
  obtain ⟨_,G,L,onto,eq,gg,shape⟩ := rankTwo_residueQuotient char geo cod model
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have sur := geometricQuotient_surjective L onto
  have pull : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have mask : {h | (hessian (geometric F) h).rank<6}=P ⁻¹' {h | (hessian (geometric G) h).rank<6} := by
    ext h
    change (hessian (geometric F) h).rank<6 ↔ (hessian (geometric G) (P h)).rank<6
    rw [pull,cubicHessian_rank_surjectivePullback P sur (G:=geometric G) (gg.1.map _)]
  rw [mask]
  exact codimAtLeast_surjectivePreimage P sur (rankTwo_displacementRanks _ (gg.1.map _) shape).2

theorem rankTwo_allOppositeRows (n : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n) (ψ : AddChar k ℂ),3<ringChar k → geoForm 3 F → singularCodim F 3 →
    rankTwoPresentation (geometric F) → ψ≠1 →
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
  obtain ⟨_,G,L,onto,eq,gg,shape⟩ := rankTwo_residueQuotient char geo cod model
  have eff := (rankTwo_residueQuotient char gg ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod) shape).1
  obtain ⟨small,medium⟩ := rankTwo_displacementRanks (geometric G) (gg.1.map _) shape
  have mid : codimAtLeast {h | (hessian (geometric G) h).rank≤4} 1 :=
    codim_subset (fun _ m ↦ m.trans_lt (by decide : 4<6)) medium (by decide)
  have base := SingleLineRankOneQuadric.includeZero G ψ nt (eight k G ψ gg.1 eff nt (by omega) small mid)
  rw [eq]
  simpa only [Set.preimage_univ] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) base

end DimensionGrowth.SingleLineOrdinaryRuling
