/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptScalarRankDescent
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinarySmoothTorusRows

/-! Public rank cutoff for the smooth binary cubic of the count with a plane in the base,
using only scalar-fibre concentration. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.RatioLeray
open CubicRatio EndpointOrthogonality KummerSign BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable {k : Type} [Field k] [Fintype k] (P : Poly k 2) (hom : P.IsHomogeneous 3)
  (smooth : singularCone (geometric P) ⊆ {0}) (U : k) (nz : U ≠ 0)
  (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (tame : Nat.Coprime 3 (ringChar k))
  (w : Vec (Alg k) 3) (w₂ : w 2 ≠ 0)
local notation "K" => Alg k
local notation "R" => LaurentPolynomial (K)
local notation "F" v:arg => C (v:K) * geometric P + (C (w 0)*X 0 + C (w 1)*X 1 : Poly (K) 2)

include odd tame hom smooth nt w₂ nz in
/-- For every geometrically smooth homogeneous binary cubic in odd
characteristic prime to three, κ≠0 eliminates the critical top row of
the ratio pencil. Only the public ranks of the unpulled scalar fibres
above the cutoff remain as an input. -/
theorem binarySmoothRatio_rank_zero_of_scalarRanks (u : ℕ) (upper : ∀ q > u, q ≤ 4 → ∀ v : (Alg k)ˣ,
    referenceEtale.rank (geometricPolynomialPhase Set.univ (F v)) ψ 0 q = 0)
    (d : ℕ) (bound : u+2 ≤ d) : referenceEtale.rank (ratioPhase P U) ψ w d = 0 := by
  let := groundAlgebra (k:=k)
  let M : TauCeti.Compactification (Spec.algebraMap (R) (Poly (R) 2)) := polynomialSpaceCompactification (R) 2
  have two : IsUnit (2:Poly (R) 2) := by
    simpa only [map_ofNat] using (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap (K) (Poly (R) 2))
  let et := (cover_finiteEtale (1:Poly (R) 2) isUnit_one two).1
  apply binaryRatio_rank_zero_of_scalarRanks_lisse ψ odd nt U nz P w w₂ hom.totalDegree_le M et u upper _ d bound
  exact binarySmoothTorus_signedRows (geometric P) (hom.map _) smooth w odd tame
    geometricCoefficientEmbedding ψ M et u

end DimensionGrowth.RatioLeray
