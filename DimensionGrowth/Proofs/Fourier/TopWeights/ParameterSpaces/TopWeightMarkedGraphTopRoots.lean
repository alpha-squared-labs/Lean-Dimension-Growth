/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedGraphSpectrum
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPointedFibreNonempty

/-! The actual arithmetic marked affine fibre computes the rank in every
degree and the full weight-i multiset in the last surviving degree. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections EtaleLinearHom
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [Algebra E (Alg k)]
    [IsScalarTower k E (Alg k)] {p n b : ℕ} (A : Phase k p n) (u : Vec E p)
local notation "t" => extendVec (algebraMap E (Alg k)) u
local notation "G" => graph (A.domain (t)) (A.value (t)) (A.unit (t))
local notation "v₀" => ((0 : Fin 2).natAdd n)
local notation "w₀" => ((1 : Fin 2).natAdd n)
local notation "C₀" => markedChartRing E (w₀)
local notation "coord" j:arg => algebraMap (Poly E (n+2)) (C₀) (X j)
local notation "Λ" => Integral k
local notation "T" => canonicalSupportCut E (G) ((n+2)+1)
local notation "f" => markedChartStructure E (w₀)
variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (et : Algebra.Etale (markedChartRing E ((1 : Fin 2).natAdd n)) (Cover (algebraMap (Poly E (n+2))
      (markedChartRing E ((1 : Fin 2).natAdd n)) (X ((1 : Fin 2).natAdd n)))))
    (J : CompactificationOf (Over.mk (markedChartStructure E ((1 : Fin 2).natAdd n))))
    (prime q : ℕ) [Fact prime.Prime] [CharP E prime] (card : Fintype.card E = prime^q)
local notation "roots" => arithmeticMarkedGraphRoots A u ι ψ et J prime q card

omit [IsScalarTower k E (Alg k)] in
/-- The selector on an empty arithmetic graph has zero compact
Frobenius multiset in every degree on the entire marked chart. -/
theorem arithmeticMarkedGraphRoots_empty (empty : A.domain (t) = ∅) (i : ℕ) : (roots) i = 0 := by
  have gone : (G) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    (show front (n:=2) x ∈ (∅ : Set (Vec (Alg k) n)) from empty ▸ hx.1).elim
  let a := markedChartOpen E (w₀)
  let T₁ := (T).pull a
  have off (x : Spec (.of (C₀))) : x ∉ T₁.support := by
    intro inside
    apply canonicalMarkedCut_offExterior (G) (w₀) (n+2) x inside
    change ¬ (vanishingIdeal (Alg k) (G)).comap (MvPolynomial.map (algebraMap E (Alg k))) ≤ (a x).asIdeal
    rw [gone,vanishingIdeal_empty,Ideal.comap_top,top_le_iff]
    exact (a x).isPrime.ne_top
  have zero : IsZero (T₁.selector (Λ)) := by
    apply (Functor.isZero_iff _).mpr
    intro F
    apply geometricStalks_conservative.isZero_iff.mpr
    intro x
    exact ((T₁.selector_stalks (Λ) F) _ (geometricPoint x)).2 (by rw [geometricPoint_image]; exact off x)
  let : IsDomain (C₀) := Localization.Away.isDomain (X_ne_zero (w₀))
  let := ((algebraMap E (C₀)).comp (algebraMap k E)).toAlgebra
  exact compactFrobeniusRoots_zero ι ψ (Ω:=Alg E) (f) J prime q card
    (signedTower (k:=k) (coord (v₀)) (coord (w₀)) et) (T₁.selector (Λ)) zero (i:ℤ)

variable (odd : ringChar k ≠ 2) (desc : A.definedOver) (size : A.bounded b) (hp : 2 ≠ prime)
include odd desc size hp in
theorem arithmeticMarkedGraphRoots_card (seed : EtaleData) (i : ℕ) :
    ((roots) i).card = ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ (t) i := by
  by_cases non : (A.domain (t)).Nonempty
  · have := arithmeticGraphChart_nontrivial A u size non
    obtain ⟨L,eq⟩ := arithmeticMarkedGraphRoots_restrict A u ι ψ et J prime q card odd
    exact (congrArg Multiset.card (eq i)).trans (reducedGraphCompactRoots_card A u desc size ι ψ odd _ L prime q card
      (arithmeticGraphIdeal_map A u desc) non hp seed i)
  · have empty := Set.not_nonempty_iff_eq_empty.mp non
    have low : affineDim (A.domain (t)) ≤ 1 := by
      rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton]
      exact bot_le
    rw [arithmeticMarkedGraphRoots_empty A u ι ψ et J prime q card empty i,
      geometricRanks_low _ ι A ψ (t) i low,geometricOpenRanks_empty _ ι A ψ (t) i empty,Multiset.card_zero]

variable (raw : EtaleData)
local notation "σ₀" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
include odd desc size hp in
/-- Over every finite definition field, with arbitrary compactification
of the marked open, the only cutoff is on the original ranks. -/
theorem arithmeticSeed_topRoots_markedGraph (nt : ψ ≠ 1) {i : ℕ} (hi : i ≤ 2*n)
    (cut : ∀ j > i, (((σ₀).withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ (t) j = 0) :
    ((σ₀).eigenvalues A ψ (IsScalarTower.toAlgHom k E (Alg k)) u i).filter
      (fun β ↦ ‖β‖ = (residueSize E)^((i:ℝ)/2)) =
      ((roots) i).filter (fun β ↦ ‖β‖ = (residueSize E)^((i:ℝ)/2)) := by
  by_cases non : (A.domain (t)).Nonempty
  · have := arithmeticGraphChart_nontrivial A u size non
    obtain ⟨L,eq⟩ := arithmeticMarkedGraphRoots_restrict A u ι ψ et J prime q card odd
    rw [eq i]
    exact arithmeticSeed_topRoots_reducedGraph A u desc size ι ψ odd _ L prime q card raw
      (arithmeticGraphIdeal_map A u desc) non nt hp hi cut
  · have empty := Set.not_nonempty_iff_eq_empty.mp non
    have fin : (A.domain (t)).Finite := empty ▸ Set.finite_empty
    let e := IsScalarTower.toAlgHom k E (Alg k)
    have zero := Multiset.card_eq_zero.mp ((finitePhaseSpectrum_card e A desc u ψ fin).trans
      (show (A.domain (t)).ncard = 0 from empty ▸ Set.ncard_empty _))
    rw [arithmeticMarkedGraphRoots_empty A u ι ψ et J prime q card empty i]
    have yes : A.definedOver ∧ (A.domain (extendVec e.toRingHom u)).Finite := ⟨desc,fin⟩
    change ((σ₀).eigenvalues A ψ e u i).filter _ = _
    simp only [withFinitePhaseSpectra,dite_eq_left yes,zero,ite_self]

end DimensionGrowth.Deligne
