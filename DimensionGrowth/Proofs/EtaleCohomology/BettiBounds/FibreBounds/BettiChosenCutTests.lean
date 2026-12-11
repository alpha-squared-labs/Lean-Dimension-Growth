/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiUniformSelector
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerUnitChart
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank

/-! Every finite open cut on a fixed affine model admits polynomial
tests. For the common geometric selectors, cut_bounded and
unitChartCut_bounded also give tests uniform in the support. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Finset MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k R : Type} [Field k] [CommRing R] {n : ℕ} {X : Scheme.{0}}
local notation "P" => Poly k n
local notation "Sh" => Sheaf X.smallEtaleTopology (ModuleCat.{0} R)

private theorem open_polynomialTests (I : Ideal P) (π : X ⟶ Spec (.of (P ⧸ I)))
    [IsOpenImmersion π] (U : X.Opens) :
    ∃ t : Finset P, ∀ x : X, x ∉ U ↔ ∀ f ∈ t, Ideal.Quotient.mk I f ∈ (π x).asIdeal := by
  classical
  let W := π '' (U : Set X)
  have op : IsOpen W := π.isOpenEmbedding.isOpenMap _ U.isOpen
  obtain ⟨J, eq⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp op.isClosed_compl
  obtain ⟨s, span⟩ := J.fg_of_isNoetherianRing
  let lift (a : P ⧸ I) := (Ideal.Quotient.mk_surjective (I := I) a).choose
  have rep (a : P ⧸ I) : Ideal.Quotient.mk I (lift a) = a :=
    (Ideal.Quotient.mk_surjective (I := I) a).choose_spec
  refine ⟨s.image lift, fun x ↦ ?_⟩
  have inside : π x ∈ W ↔ x ∈ U := π.isOpenEmbedding.injective.mem_set_image
  change (¬x ∈ U) ↔ _
  rw [← inside]
  change π x ∈ Wᶜ ↔ _
  rw [eq, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, ← span, Ideal.span_le]
  simp [Set.subset_def, rep]

/-- For a fixed cut and a fixed affine chart, all its finite open tests
can be replaced by polynomial tests in the original coordinates. This
also applies to the cut already selected in the geometric ranks. -/
theorem chosenCut_polynomialTests (I : Ideal P) (π : X ⟶ Spec (.of (P ⧸ I)))
    [IsOpenImmersion π] (L : Sh ⥤ Sh) (cut : FourierFiniteCut L) :
    ∃ t : Finset P, decidesCut I π L t := by
  classical
  obtain ⟨s, rule⟩ := cut
  choose t eq using open_polynomialTests I π
  refine ⟨s.biUnion t, fun g dec ↦ rule g (fun U hU ↦ ?_)⟩
  by_cases inside : ∃ y, g y ∈ U
  · obtain ⟨y, hy⟩ := inside
    left
    intro x
    by_contra out
    refine (fun off : g y ∉ U ↦ off hy) ?_
    apply (eq U (g y)).mpr
    intro f hf
    exact ((dec f (mem_biUnion.mpr ⟨U,hU,hf⟩)).resolve_right
      (fun off ↦ off x ((eq U (g x)).mp out f hf))) y
  · exact .inr fun x hx ↦ inside ⟨x,hx⟩

end DimensionGrowth.BettiPhaseGraph

namespace DimensionGrowth.ConstructiblePhaseModel
open BettiPhaseGraph
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
variable (M : ConstructiblePhaseModel (k := k) S v)
local notation "I" => vanishingIdeal (Alg k) S
local notation "Q" => fourierComponentRing S

theorem cut_has_polynomialTests :
    ∃ t : Finset (Poly (Alg k) n), decidesCut (I) (𝟙 (Spec (.of (Q)))) M.cut t :=
  chosenCut_polynomialTests (I) _ M.cut M.cut_finite

theorem unitChartCut_has_polynomialTests :
    ∃ t : Finset (Poly (Alg k) n), decidesCut (I) (Spec.algebraMap (Q) M.unitChart) M.unitChartCut t := by
  let π := Spec.algebraMap (Q) M.unitChart
  let : IsOpenImmersion π := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (Q)) M.phase
  exact chosenCut_polynomialTests (I) π M.unitChartCut M.unitChartCut_finite

end DimensionGrowth.ConstructiblePhaseModel
