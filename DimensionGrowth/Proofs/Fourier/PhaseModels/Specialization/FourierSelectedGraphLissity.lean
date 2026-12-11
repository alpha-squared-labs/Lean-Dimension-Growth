/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalGraphFibreComparison
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion
import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization

/-! A genuinely constructible signed graph on a principal parameter component.
The specialised canonical trees and the selected compact rows determine
the stalk-model comparison in the shared geometric signature. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph BettiIncidenceBaseChange EllipticArtinSchreier FiniteParameterChart
open KummerSign ArtinSchreierTwist.FiniteCoefficients Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n b : ℕ} (A : Phase k p n) (size : A.bounded b)
    (I : Ideal (Poly (Alg k) p)) [I.IsPrime] (D : Poly (Alg k) p) (hD : D ∉ I)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Ω" => Alg k
local notation "Loc" => Localization.Away (Ideal.Quotient.mk I D)
local notation "last₀" => ((0 : Fin 2).natAdd n)
local notation "last₁" => ((1 : Fin 2).natAdd n)
local notation "chart" => markedChartRing (Loc) (last₁)
local notation "coord" i:arg => algebraMap (Poly (Loc) (n+2)) (chart) (X i)
local notation "π" => markedChartStructure (Loc) (last₁)
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
variable [Nontrivial (markedChartRing (Localization.Away (Ideal.Quotient.mk I D)) ((1 : Fin 2).natAdd n))]
    (T : OpenClosedCut (Spec (.of (Poly (Localization.Away (Ideal.Quotient.mk I D)) (n+2)))))
    (cut : ∀ z : points I D, T.pull (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin (n+2)) (evaluation I D z)))) =
      canonicalSupportCut (Alg k) (graph (A.domain z.val) (A.value z.val) (A.unit z.val)) ((n+2)+1))
    (B : BigEtaleSite.{0}) (hB : B.Contains (Spec (.of (Localization.Away (Ideal.Quotient.mk I D)))))
local notation "Z" => B.obj (Spec (.of (Loc))) hB
local notation "O" => ↥(characterOrder ι ψ)
local notation "J₀" => SmallEtale.topology B (Z).obj (Z).property
local notation "ab" => sheafCompose (J₀) (forget₂ (ModuleCat.{1} (O)) AddCommGrpCat.{1})
local notation "tr" => T.pull (markedChartOpen (Loc) (last₁))

include size hD cut odd in
/-- The canonical graph cut and lissity of its actual compact rows on the
principal component yield the original constructible signed lissity witness. -/
theorem constructibleSignedCompactLissity_of_selectedGraph (j : CompactificationOf (Over.mk (π)))
    (et : Algebra.Etale (chart) (Cover (coord (last₁)))) (i : ℕ)
    (lisse : ∀ d, isFiniteLocallyConstantAbelianSheaf.{0,1,1} (J₀)
      ((ab).obj ((selectedOrderCohomology (coord (last₀)) (coord (last₁)) (tr) ι ψ et B (Z) (π) j i).obj d))) :
    ConstructibleSignedCompactLissity ι ψ A i (points I D) := by
  let : IsDomain (Loc) := Localization.Away.isDomain (fun h ↦ hD (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let : ConnectedSpace (Z).obj := IrreducibleSpace.connectedSpace (PrimeSpectrum (Loc))
  have := markedChart_smooth (Loc) (last₁)
  obtain ⟨imm,coords,image,labels⟩ := selectedGraphParameter_labels I D A size T cut
  let unit := IsLocalization.Away.algebraMap_isUnit (S := chart) (X (last₁) : Poly (Loc) (n+2))
  apply ConstructibleSignedCompactLissity.ofSelectedTower size odd B (Z) (inclusion I D) imm
    (fun z ↦ sp (evaluation I D z)) coords image (chart) (coord (last₀)) (coord (last₁)) unit et (tr) (π) j
    labels (selectedOrderDiagram_torsion _ _ _ ι ψ et) lisse
  intro z
  exact originalGraphFibreComparison A size z.val odd ι ψ (selectedParameterEvaluation I D z) T (cut z) B hB j et i etaleSignature_nonempty.some

end DimensionGrowth.Fourier
