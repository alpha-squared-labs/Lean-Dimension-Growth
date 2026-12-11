/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneCharacterTowerRetract
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTensorDiagramPullback

/-! The compact modules defining the shared geometric rank are genuine
summands of the cohomology of the geometric permutation sheaves, with the
same cut, compactification, integral transitions and specialization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open FourierConstructibleCurve ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
    {S : Set (Vec (Alg k) n)} {v u : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
    (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ)
local notation "B" => fourierComponentRing S
local notation "E" => ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)

omit [Fintype k] in
include M in
theorem phaseCoordinateRing_nontrivial : Nontrivial (B) :=
  (FourierConstructibleCurve.evaluation S ⟨M.inhabitedDomain.choose,
    MvPolynomial.zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial

omit [Fintype k] in
include odd in
theorem geometricTwo_neZero : NeZero (2 : Alg k) := ⟨by
  simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩

/-- The additive permutation module computed on the compactification chosen
in the definition of the project's constructible rank. -/
def geometricPhasePermutationModule : ModuleCat.{0} Coeff :=
  letI := phaseCoordinateRing_nontrivial M
  letI := geometricTwo_neZero odd
  letI := ((algebraMap (Alg k) (B)).comp (algebraMap k (Alg k))).toAlgebra
  let j := (fourierAmbientCoverModel (k := k) (K := Alg k) M.phase).base.j
  (E).obj (limit (geometricPermutationLevels (k := k) M.phase ⋙ M.cut ⋙ fourierCompactModuleFunctor j (Integral k) i))

def constructibleCharacterRetract :
    Retract (M.compactModule odd ι ψ i) (geometricPhasePermutationModule M odd ι ψ i) := by
  letI := phaseCoordinateRing_nontrivial M
  letI := geometricTwo_neZero odd
  letI := ((algebraMap (Alg k) (B)).comp (algebraMap k (Alg k))).toAlgebra
  exact geometricCharacterCompactRetract M.phase odd (fourierAmbientCoverModel (k := k) (K := Alg k) M.phase).base.j
    M.cut i ι ψ

local notation "loc" => algebraMap (B) U.unitChart
local notation "KummerPerm" => KummerSign.permutationSheaf (loc U.phase) (U.unitChartEtale odd nz) (Integral k)

/-- On the unit chart both finite torsors now occur with their permutation
sheaves. The tower still uses the geometric mask defining the signed rank. -/
def geometricDoublePermutationModule : ModuleCat.{0} Coeff :=
  letI := U.unitChart_nontrivial nz
  letI := ((algebraMap (Alg k) U.unitChart).comp (algebraMap k (Alg k))).toAlgebra
  let j := (U.unitCompactification odd).j
  let cut := tensorCoefficientRight (KummerPerm) ⋙ U.unitChartCut
  (E).obj (limit (geometricPermutationLevels (k := k) (loc M.phase) ⋙ cut ⋙ fourierCompactModuleFunctor j (Integral k) i))

/-- Composition of the sign transfer with the natural additive character
retract on exactly the tower whose limit is the geometric signed module. -/
def constructibleSignedCharacterRetract :
    Retract (M.signCompactModule U nz odd ι ψ i) (geometricDoublePermutationModule M U nz odd ι ψ i) := by
  letI := U.unitChart_nontrivial nz
  letI := ((algebraMap (Alg k) U.unitChart).comp (algebraMap k (Alg k))).toAlgebra
  apply (M.signCompactRetract U nz odd ι ψ i).trans
  exact geometricCharacterCompactRetract (loc M.phase) odd (U.unitCompactification odd).j
    (tensorCoefficientRight (KummerPerm) ⋙ U.unitChartCut) i ι ψ

/-- A compact character module has the dimension of the image of its
splitting projector in the permutation module, in every degree. -/
theorem retract_rank_eq_projectorImage {V W : ModuleCat.{0} Coeff} (t : Retract V W) :
    Module.finrank Coeff V = Module.finrank Coeff (LinearMap.range (t.r ≫ t.i).hom) := by
  change Module.finrank Coeff V = Module.finrank Coeff (LinearMap.range (t.i.hom.comp t.r.hom))
  have surj := (ModuleCat.epi_iff_surjective t.r).mp inferInstance
  rw [LinearMap.range_comp_of_range_eq_top t.i.hom (LinearMap.range_eq_top.mpr surj)]
  exact (LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective t.i).mp inferInstance)).symm

section Ranks
variable {m : ℕ} (base : EtaleData) (A : Phase k m n) (z : Vec (Alg k) m)
local notation "S₀" => A.domain z
variable (P : ConstructiblePhaseModel (k := k) (A.domain z) (A.value z))
    (Q : ConstructiblePhaseModel (k := k) (A.domain z) (A.unit z))

theorem geometricRank_eq_additiveProjectorImage (dim : 1 < affineDim (S₀))
    (unit : ∀ x ∈ (S₀), A.unit z x = 1) :
    (base.withGeometricRanks ι).rank A ψ z i =
      let t := constructibleCharacterRetract P odd ι ψ i
      Module.finrank Coeff (LinearMap.range (t.r ≫ t.i).hom) :=
  (geometricRanks_constructible base ι A ψ z i odd dim unit P).trans
    (retract_rank_eq_projectorImage (constructibleCharacterRetract P odd ι ψ i))

theorem geometricRank_eq_signedProjectorImage (nonzero : ∀ x ∈ (S₀), A.unit z x ≠ 0)
    (nontrivial : ¬ ∀ x ∈ (S₀), A.unit z x = 1) :
    (base.withGeometricRanks ι).rank A ψ z i =
      let t := constructibleSignedCharacterRetract P Q nonzero odd ι ψ i
      Module.finrank Coeff (LinearMap.range (t.r ≫ t.i).hom) :=
  (geometricRanks_kummer base ι A ψ z i P Q nonzero odd nontrivial).trans
    (retract_rank_eq_projectorImage (constructibleSignedCharacterRetract P Q nonzero odd ι ψ i))

end Ranks
end DimensionGrowth.Deligne
