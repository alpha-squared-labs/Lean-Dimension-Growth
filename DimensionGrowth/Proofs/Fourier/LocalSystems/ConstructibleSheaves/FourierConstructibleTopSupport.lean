/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleAdicOriginal
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportFiniteDefinition

/-! The full untwisted `Claim.fourierSupport` support statement on the original frequencies.
The rank comparison is made with one specified compactification and cut
functor, chosen with its actual sheaf restriction on each marked chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- All geometric choices needed for the leading compact Fourier stalk. -/
structure FourierConstructibleTopRealization {k : Type} [Field k] [Fintype k] {b p n m e : ℕ}
    (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)
    (dim : affineDim (T.domain z) = ↑(e+1)) (N : ℕ) where
  model : FourierAmbientCoverModel (k := k) (K := Alg k)
    (Ideal.Quotient.mk (vanishingIdeal (Alg k) (T.domain z)) (T.phasePolynomial z w))
  y : {C | topComponent (T.domain z) C (e+1)} → Fin (e+1) → Poly (Alg k) n
  t : {C | topComponent (T.domain z) C (e+1)} → Fin (e+1)
  g : {C | topComponent (T.domain z) C (e+1)} → Poly (Alg k) (e+1)
  charts : ∀ C, FourierPhaseProjectionChartData (T.domain z) C.val (T.phasePolynomial z w) (e+1) N C.property.2.1
      (y C) (t C) (g C)
  cover : ∀ C, FourierAmbientChartCohomology (P := T.phasePolynomial z w) (y := y C) (g := g C) dim C.property model
  selector : let V := Spec (.of (fourierComponentRing (T.domain z)))
    Sheaf V.smallEtaleTopology (ModuleCat.{0} (Integral k)) ⥤ Sheaf V.smallEtaleTopology (ModuleCat.{0} (Integral k))
  additive : selector.Additive
  stalks : ∀ F, FourierConstructibleStalks (T.constructibleSchemeDomain size z) F (selector.obj F)
  restriction : ∀ F C, let v := fourierChartInClosure dim C (y C) (g C)
    let res := arithmeticPullback v (ModuleCat.{0} (Integral k))
    Nonempty (res.obj (selector.obj F) ≅ res.obj F)

/-- A size-dependent bound, fixed before the rank or its coefficient embedding. -/
def fourierConstructibleTopCutoff (b : ℕ) : ℕ :=
  max 2 (max (fourier_uniformOriginalConstructibleAdicTop b).choose (Twists.fourierTopComponentThreshold b).choose)

variable {k : Type} [Field k] [Fintype k] {b p n m e N : ℕ}
  (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)
  (dim : affineDim (T.domain z) = ↑(e+1))
local notation "I₀" => {C | topComponent (T.domain z) C (e+1)}
local notation "V₀" => Spec (.of (fourierComponentRing (T.domain z)))

/-- Select once for this fibre and frequency. The specified selector agrees
as a module sheaf on the entire interior of every marked chart. -/
@[no_expose] def fourierChosenConstructibleTop (high : fourierConstructibleTopCutoff b < ringChar k)
    (off : w ∉ T.levelExceptions (e+1) z) : FourierConstructibleTopRealization T size z w dim (fourierConstructibleTopCutoff b) := by
  apply Classical.choice
  let h := fourier_uniformOriginalConstructibleAdicTop b
  have le : h.choose ≤ fourierConstructibleTopCutoff b := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨M,y,t,g,bound,data,_⟩ := h.choose_spec k (le.trans_lt high) p n m T size z w e dim off
  let v C := fourierChartInClosure dim C (y C) (g C)
  obtain ⟨O,_,_,_,_,_,rangeO⟩ := bound.openUnion
  have union : (O : Set (V₀)) = ⋃ C, Set.range (v C) := by rwa [← Scheme.Opens.range_ι]
  have inside : (O : Set (V₀)) ⊆ T.constructibleSchemeDomain size z := by
    rw [union]
    exact Set.iUnion_subset fun C ↦ (data C).1.range_subset_schemeDomain dim C (T.baseFibre_complexity size z)
  obtain ⟨D,add,cut⟩ := fourierConstructibleFunctor_interior (R := Integral k)
    (T.constructibleSchemeDomain_isConstructible size z) O inside
  refine ⟨{
    model := M
    y := y
    t := t
    g := g
    charts := ?_
    cover := fun C ↦ (data C).2.2
    selector := D
    additive := add
    stalks := fun F ↦ (cut F).1
    restriction := ?_
  }⟩
  · intro C
    obtain ⟨mark,coord,ng,ind,fd,deg,rest⟩ := (data C).1
    exact ⟨mark,coord,ng,ind,fd,deg.trans le,rest⟩
  · intro F C
    have on : Set.range (v C) ⊆ (O : Set (V₀)) := by
      rw [union]
      exact fun _ hC ↦ Set.mem_iUnion.mpr ⟨C,hC⟩
    exact ⟨fourierRestriction_insideOpen (v C) O on (cut F).2.some⟩

variable {T size z w dim}
/-- The specialized module for this exact model and the original reductions. -/
abbrev FourierConstructibleTopRealization.specialized (A : FourierConstructibleTopRealization T size z w dim N)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : ModuleCat.{0} Coeff :=
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
    (limit (fourierAmbientCutCompactDiagram (P := T.phasePolynomial z w) dim A.model A.selector (2*(e+1))))

theorem FourierConstructibleTopRealization.specialized_isZero (A : FourierConstructibleTopRealization T size z w dim N)
    (large : 2^Nat.card (I₀) < ringChar k) (bound : FourierFiniteTypeDimensionBound (Alg k) e)
    (degree : FourierStacksExtTopDegree (Alg k) (e+1)) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero (A.specialized ι ψ) := by
  have := A.additive
  exact (fourierAmbientCutCompact_phaseTop dim A.model A.y A.t A.g A.charts A.cover A.selector
    (fun a C ↦ A.restriction ((fourierAmbientIntegralLevels dim (T.phasePolynomial z w)).obj ⟨a⟩) C)
    large bound degree).2 ι ψ nt

/-- The rank of the supplied étale realization at the original parameter
and frequency agrees with the dimension of the specialized group of the
already chosen model, for one coefficient realization at that point. -/
def FourierConstructibleTopRankComparison (H : EtaleData) : Prop :=
  ∀ (b : ℕ) (k : Type) [Field k] [Fintype k] (high : fourierConstructibleTopCutoff b < ringChar k),
    ∀ (p n m : ℕ) (T : Twists k p n m) (size : T.size b), T.unit = 1 → T.finiteFibres →
      ∀ z w (e : ℕ) (dim : affineDim (T.domain z) = ↑(e+1)) (off : w ∉ T.levelExceptions (e+1) z)
        (ψ : AddChar k ℂ), ψ ≠ 1 → ∃ ι : Coeff →+* ℂ,
        H.rank T.family ψ (Fin.append z w) (2*(e+1)) =
          finrank Coeff ((fourierChosenConstructibleTop T size z w dim high off).specialized ι ψ)

/-- Genuinely nonzero top rank detects a constant phase component on the
original frequency space, including zero-dimensional fibres. -/
theorem topPhaseComponents_of_constructibleTopRank (H : EtaleData)
    (bound : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierFiniteTypeDimensionBound (Alg k) e)
    (degree : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierStacksExtTopDegree (Alg k) (e+1))
    (compare : FourierConstructibleTopRankComparison H) : TopPhaseComponentInput H false := by
  intro b
  refine ⟨fourierConstructibleTopCutoff b,?_⟩
  intro k _ _ high p n m T ψ nt size unit fin z e dim w hw
  cases e with
  | zero =>
    have nonempty : (T.domain z).Nonempty := by
      by_contra! empty
      rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dim
      exact WithBot.bot_ne_coe dim
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨{x},point_topComponent hx,fun u hu v hv ↦ by
      rw [Set.mem_singleton_iff] at hu hv
      rw [hu,hv]⟩
  | succ e =>
    apply (T.levelExceptions_iff z w dim (Nat.succ_pos e)).mp
    by_contra off
    let A := fourierChosenConstructibleTop T size z w dim high off
    have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left 2 _).trans_lt high)
    have card := (Twists.fourierTopComponentThreshold b).choose_spec k
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt high) p n m T size z (e+1) dim
    obtain ⟨ι,heq⟩ := compare b k high p n m T size (unit rfl) fin z w e dim off ψ nt
    have := ModuleCat.isZero_iff_subsingleton.mp (A.specialized_isZero card (bound k odd e) (degree k odd e) ι ψ nt)
    exact hw (heq.trans (finrank_zero_of_subsingleton (M := A.specialized ι ψ)))

/-- With the twist unit equal to one, Fourier rank support gives the ordinary complexity and
support estimate and the component-span improvement in the original frequency space. -/
theorem fourierSupport_of_constructibleTopRank (H : EtaleData) (fourier : Claim.perverseFourierInput H)
    (bound : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierFiniteTypeDimensionBound (Alg k) e)
    (degree : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierStacksExtTopDegree (Alg k) (e+1))
    (compare : FourierConstructibleTopRankComparison H) : supportStatement H false :=
  fourierSupport_of_topPhaseComponents H false fourier (topPhaseComponents_of_constructibleTopRank H bound degree compare)

end DimensionGrowth
