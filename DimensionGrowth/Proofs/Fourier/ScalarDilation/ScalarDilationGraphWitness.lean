/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphSelected
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphBound
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformSelectedGraphOpens

/-! The public punctured-line signed lissity witness for scalar dilation,
from the order-lisse compact rows of the constant original marked graph. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.ScalarDilation
open DimensionGrowth.Fourier Fourier.FiniteParameterChart BettiIncidenceBaseChange Deligne BettiPhaseGraph
  KummerSign EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {k : Type} [Field k] [Fintype k] {n b : ℕ} (A : Phase k 0 n) (size : A.bounded b)
    (I : Ideal (Poly (Alg k) 1)) [I.IsPrime]
local notation "Ω" => Alg k
local notation "D" => (X (0:Fin 1) : Poly (Ω) 1)
local notation "Q" => Poly (Ω) 1 ⧸ I
local notation "Loc" => Localization.Away (Ideal.Quotient.mk I (D))
local notation "c" => (IsLocalization.Away.algebraMap_isUnit (S:=(Loc)) (Ideal.Quotient.mk I (D))).unit
local notation "x₀" => (0:Fin 2).natAdd n
local notation "x₁" => (1:Fin 2).natAdd n
local notation "C₀" => markedChartRing (Loc) (x₁)
local notation "loc" => algebraMap (Poly (Loc) (n+2)) (C₀)
local notation "r" => (loc) (X (x₀))
local notation "w" => (loc) (X (x₁))
local notation "π" => markedChartStructure (Loc) (x₁)
local notation "g₀" => graph (A.domain 0) (A.value 0) (A.unit 0)
local notation "old" => ((canonicalSupportCut (Ω) (g₀) ((n+2)+1)).pull
    (componentSelectorFibreMap (n+2) (algebraMap (Ω) (Loc)))).pull (markedChartOpen (Loc) (x₁))

include size in
/-- The row hypothesis is stated on the unchanged graph and in the
coefficient order of the original additive character. A fresh site and the
two tree/coordinate comparisons produce the shared lissity witness. -/
theorem puncturedGraphLissity_of_constantGraph (hD : (D) ∉ I) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ)
    (rows : ∀ [Nontrivial (C₀)] (J : CompactificationOf (Over.mk (π))) (et : Algebra.Etale (C₀) (KummerSign.Cover (w)))
      (t : ℕᵒᵖ), IsFiniteTypeLocallyConstant ↥(characterOrder ι ψ) (Spec (.of (Loc))).smallEtaleTopology
        (PhasePair.relativeCompactCohomology ↥(characterOrder ι ψ) (π) J
          ((selectedOrderDiagram ((loc) (C ((c):(Loc))) * (r)) (w) (old) ι ψ et).obj t) (i:ℤ))) :
    ConstructibleSignedCompactLissity ι ψ (dilation A) i (points I (D)) := by
  have : IsDomain (Loc) := Localization.Away.isDomain (fun eq ↦ hD (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  have : IsDomain (C₀) := Localization.Away.isDomain (MvPolynomial.X_ne_zero (x₁))
  have : SmoothOfRelativeDimension (n+2) (π) := markedChart_smooth _ _
  let J := (hasCompactification_of_compactSpace_quasiSeparatedSpace (π)).choose
  have u : IsUnit (w) := IsLocalization.Away.algebraMap_isUnit (S:=(C₀)) _
  have two : IsUnit (2:(C₀)) := by simpa only [map_ofNat] using
    (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k (C₀))
  let et := (cover_finiteEtale (w) u two).1
  let B := BigEtaleSite.containing (Spec (.of (Loc)))
  have hB := BigEtaleSite.contains_containing (Spec (.of (Loc)))
  obtain ⟨b',bound⟩ := dilation_bounded b
  let T := relativeGraphCut A (algebraMap (Ω) (Loc)) (c) ((n+2)+1)
  apply constructibleSignedCompactLissity_of_selectedGraph (dilation A) (bound k n A size) I (D) hD odd ι ψ T
    (fun z ↦ puncturedGraphCut_fibre A I size z ((n+2)+1)) B hB J et i
  apply markedGraphSelectedCohomology_lisse A (algebraMap (Ω) (Loc)) (c) ((n+2)+1) ι ψ odd et B hB J J i
  intro t
  apply selectedOrderCohomology_finiteOfLisse _ _ _ ι ψ et B (B.obj _ hB) (π) J i t
  exact rows J et t

end DimensionGrowth.ScalarDilation
