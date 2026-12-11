/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinarySmoothFrequencyRanks
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinarySmoothRankCutoff
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptUpperDescent
import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptRankCutoff
import all DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSecondMoment

/-! Unconditional geometric cohomological cutoffs for the reduced binary
cubic allowed in the count with a plane in the base, including the top weight support at κ≠0. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.RatioLeray
open CubicRatio EndpointOrthogonality BettiPhaseGraph KummerSign RatioChart DimensionGrowth.Fourier
  EtaleCompactSections EtaleLinearHom EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k
local notation "R" => LaurentPolynomial (K)
variable (P : Poly k 2) (hom : P.IsHomogeneous 3) (sq : Squarefree (geometric P))
    (U : k) (nz : U ≠ 0) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (odd : ringChar k ≠ 2) (tame : Nat.Coprime 3 (ringChar k)) (w : Vec (Alg k) 3)
local notation "rnk" q:arg => referenceEtale.rank (ratioPhase P U) ψ w q
local notation "a" => algebraMap k (K) U
local notation "S" => ratioTorusSource (a) false
local notation "F" v:arg => C (v:K) * geometric P + (C (w 0) * X 0 + C (w 1) * X 1 : Poly (K) 2)
local notation "ι" => geometricCoefficientEmbedding

include hom sq nz nt odd tame in
/-- For every reduced homogeneous binary cubic, the original public rank
vanishes from degree four on at any nonzero ratio frequency. -/
theorem binaryCubicRatio_rank_zero_of_last_ne (last : w 2 ≠ 0) (d : ℕ) (high : 4 ≤ d) : rnk d = 0 := by
  have smooth := squarefreeBinaryCubicSmooth (geometric P) (hom.map _) sq
  apply binarySmoothRatio_rank_zero_of_scalarRanks P hom smooth U nz ψ nt odd tame w last 2 _ d high
  exact fun q hq _ v ↦ binarySmooth_scalarRank_above (geometric P) (hom.map _) smooth v odd tame ψ nt ![w 0,w 1] q hq

include hom sq nz nt odd tame in
/-- The original binary ratio rank vanishes above degree four at every
geometric frequency, including κ=0. -/
theorem binaryCubicRatio_rank_zero_above (d : ℕ) (high : 4 < d) : rnk d = 0 := by
  let := groundAlgebra (k:=k)
  let : IsScalarTower k (K) (R) := IsScalarTower.of_algebraMap_eq' rfl
  let := ratioTorusSource_domain (a) ((map_ne_zero _).mpr nz) (Deligne.geometricTwo_neZero odd).out false
  let M := polynomialSpaceCompactification (R) 2
  let N := polynomialSpaceCompactification (S) 2
  have two : IsUnit (2:Poly (R) 2) := by
    simpa only [map_ofNat] using (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap (K) (Poly (R) 2))
  let et := (cover_finiteEtale (1:Poly (R) 2) isUnit_one two).1
  have smooth := squarefreeBinaryCubicSmooth (geometric P) (hom.map _) sq
  have upper (q : ℕ) (hq : 2 < q) (v : (K)ˣ) :
      referenceEtale.rank (geometricPolynomialPhase Set.univ (F v)) ψ 0 q = 0 :=
    binarySmooth_scalarRank_above (geometric P) (hom.map _) smooth v odd tame ψ nt ![w 0,w 1] q hq
  apply binaryRatio_rank_zero_of_curveRows ψ P U nz w hom.totalDegree_le odd 3 N _ d (by omega)
  intro et'
  have row (q : ℕ) (hq : 2 < q) := binaryUpperRow_of_publicScalarRanks (a) ψ odd (geometric P) w M N et et' q (upper q hq)
  unfold ratioSurfaceRowCutoff
  refine ⟨fun q hq _ ↦ row q (by omega),?_⟩
  apply dyadicZero_postcompose
  exact row 3 (by decide)

include hom sq nz nt odd tame in
/-- Any nonzero top-weight fibre in degree four lies on the actual
hyperplane κ=0 in the geometric three-dimensional frequency space. -/
theorem binaryCubicRatio_topWeight_last (hit : referenceEtale.weightRank (ratioPhase P U) ψ w 4 4 ≠ 0) : w 2 = 0 := by
  by_contra nzLast
  let K₀ := Deligne.parameterResidueField w
  let x := Deligne.residueParameter w
  let t := Deligne.referenceEtale_traceAndWeights k 3 3 (ratioPhase P U) ψ odd (phase_definedOver P U)
    ⟨_,phase_bounded P hom.totalDegree_le U⟩ nt K₀ (Deligne.parameterResidueField w).val x
  obtain ⟨card,_,weights,_⟩ := t.1 4
  have zero := binaryCubicRatio_rank_zero_of_last_ne P hom sq U nz ψ nt odd tame w nzLast 4 le_rfl
  have noRoots := Multiset.card_eq_zero.mp (card.trans zero)
  have top := weights 4
  rw [noRoots] at top
  have hx : extendVec (Deligne.parameterResidueField w).val.toRingHom x = w := rfl
  exact hit (by simpa only [hx,Multiset.filter_zero,Multiset.card_zero] using top)

end DimensionGrowth.RatioLeray
