/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryOriginalCoordinateRing
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreGraphCompact
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioRankTruncation

/-! All public binary cubic ratio ranks on the very same original
three-dimensional spatial open, with its regular phase at κ. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioLeray RegularTernaryCentre BettiPhaseGraph EtaleCompactSections
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients FourierConstructibleCurve
set_option autoImplicit false
set_option quotPrecheck false
variable {k : Type} [Field k]
local notation "K" => Alg k
local notation "D" => (X (2 : Fin 3) * (1-X 2) : Poly (Alg k) 3)
local notation "R" => Localization.Away (D)

theorem binarySpatialDomain : IsDomain (R) := by
  apply Localization.Away.isDomain
  refine mul_ne_zero (X_ne_zero _) ?_
  intro h
  have eq := congrArg (eval (fun _ : Fin 3 ↦ (0 : Alg k))) h
  simp only [map_sub,map_one,eval_X,map_zero,sub_zero,one_ne_zero] at eq

attribute [local instance] binarySpatialDomain

/-- In every odd characteristic all the actual binary ranks are the
compact groups on D(ρ(1−ρ)), in their original spatial coordinates and
with the precise phase U C/(ρ(1−ρ))+l−κρ. The compactification works in
all degrees at once. -/
theorem binaryOriginal_compactRanks [Fintype k] (P : Poly k 2) (deg : P.totalDegree ≤ 3)
    (U : k) (w : Vec K 3) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) :
    ∃ (C : TauCeti.Compactification (Spec.algebraMap K (R)))
      (et : Algebra.Etale (R) (KummerSign.Cover (1:R))), ∀ i,
      referenceEtale.rank (ratioPhase P U) ψ w i =
        compactTowerRank C.j (signedTower (k:=k) (chartFraction (D) (liftedBinaryNumerator P U w)) 1 et)
          geometricCoefficientEmbedding ψ i := by
  classical
  have two : IsUnit (2:R) := by simpa only [map_ofNat] using
    (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap K (R))
  let et := (KummerSign.cover_finiteEtale (1:R) isUnit_one two).1
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  have pt : (![0,0,r] : Vec K 3) ∈ (ratioPhase P U).domain w := by
    change r ≠ 0 ∧ r ≠ 1
    simpa using hr
  obtain ⟨C,rank⟩ := referenceRank_onRegularGraph (D) (chartFraction (D) (liftedBinaryNumerator P U w))
    1 (ratioPhase P U) (phase_bounded P deg U) w ⟨_,pt⟩ (binaryOriginalGraph_eq_chartGraph P U w) et odd ψ
  exact ⟨C,et,rank⟩

end DimensionGrowth.CubicRatio
