/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalSpectrum
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneUncutRankCriterion
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueFibreWeights

/-! A single spectrum over the parameter residue field gives the public
weights and all extension traces. Its multiplicities are compared in
cohomological degree with the compact groups of the shared realization. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (seed : EtaleData) (ι : Coeff →+* ℂ) {k : Type} [Field k] [Fintype k] {m n : ℕ}
variable (A : Phase k m n) (ψ : AddChar k ℂ) (t : Vec (Alg k) m)

structure CompactFibreSpectrum where
  roots : ℕ → Multiset ℂ
  card : ∀ i, (roots i).card = ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ t i
  weight : ∀ i, ∀ α ∈ roots i, ∃ w : ℤ, w ≤ i ∧ ‖α‖ = residueSize (parameterResidueField t)^((w : ℝ)/2)
  trace : ∀ (E : Type) [Field E] [Fintype E] [Algebra k E] (j : E →ₐ[k] Alg k) (z : Vec E m),
    extendVec j.toRingHom z = t → extensionSum A j ψ z =
      ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * ((roots i).map (· ^ parameterExtensionDegree j z)).sum

/-- The original-coordinate principal-open calculation realizes all clauses
of this spectrum simultaneously over the parameter field. -/
theorem compactFibreSpectrum_principal (desc : A.definedOver) {b : ℕ} (size : A.bounded b)
    (M : ConstructiblePhaseModel (k := k) (A.domain t) (A.value t))
    (U : ConstructiblePhaseModel (k := k) (A.domain t) (A.unit t)) (g : Poly (parameterResidueField t) n)
    (principal : ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain t)), z.val ∈ A.domain t ↔
      eval z.val (MvPolynomial.map (algebraMap (parameterResidueField t) (Alg k)) g) ≠ 0)
    (odd : ringChar k ≠ 2) : Nonempty (CompactFibreSpectrum seed ι A ψ t) := by
  have nz (x) (hx : x ∈ A.domain t) : A.unit t x ≠ 0 := by
    have h := size.2.2.2.2.2 (Fin.append t x)
    simpa [joint,front,back] using h (by simpa [joint,front,back] using hx)
  obtain ⟨D,hw,ht⟩ := residuePrincipalFibre_rankWeightsTrace (seed.withBettiGraphRanks ι) ι A t desc M U g principal odd nz
  exact ⟨⟨D.signedSpectrum ψ,fun i ↦ (hw ψ i).1.symm,fun i α h ↦ by
    obtain ⟨w,le,_,eq⟩ := (hw ψ i).2 α h
    exact ⟨w,le,eq⟩,fun E _ _ _ j z eq ↦ ht E j z eq size ψ⟩⟩

variable {seed ι A ψ t}

private theorem powerWeight {q : ℝ} (hq : 1 < q) (d : ℕ) {q' : ℝ} (eq : q' = q ^ d)
    {L : Multiset ℂ} {i : ℕ} (wt : ∀ α ∈ L, ∃ w : ℤ, w ≤ i ∧ ‖α‖ = q^((w : ℝ)/2)) :
    ∀ α ∈ L.map (· ^ d), ∃ w : ℤ, w ≤ i ∧ ‖α‖ = q'^((w : ℝ)/2) := by
  intro α h
  obtain ⟨β,mem,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨w,le,hw⟩ := wt β mem
  refine ⟨w,le,?_⟩
  rw [norm_pow,hw,eq]
  exact Real.rpow_pow_comm (zero_lt_one.trans hq).le _ _

private theorem powerWeightCount {q : ℝ} (hq : 1 < q) {d : ℕ} (pos : 0 < d) {q' : ℝ} (eq : q' = q^d)
    {L : Multiset ℂ} {i : ℕ} (wt : ∀ α ∈ L, ∃ w : ℤ, w ≤ i ∧ ‖α‖ = q^((w : ℝ)/2)) (w : ℤ) :
    (L.map (normalizedFrobeniusWeight q)).count w =
      ((L.map (· ^ d)).filter (fun α ↦ ‖α‖ = q'^((w : ℝ)/2))).card := by
  have hq' : 1 < q' := eq ▸ one_lt_pow₀ hq pos.ne'
  have weights := normalizedWeights_map_pow hq L (fun α h ↦ by
    obtain ⟨s,_,hs⟩ := wt α h
    exact ⟨s,hs⟩) pos
  rw [← weights,← eq,Multiset.count_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro α mem
  obtain ⟨s,_,hs⟩ := powerWeight hq d eq wt α mem
  constructor
  · intro h
    rw [h,normalizedFrobeniusWeight_eq hq' hs]
    exact hs
  · exact fun h ↦ (normalizedFrobeniusWeight_eq hq' h).symm

variable (seed ι)

def withCompactFibreSpectra : EtaleData :=
  { seed with
    eigenvalues := fun {_ _} _ _ _ _ _ _ {_ _} A ψ j z i ↦
      if h : Nonempty (CompactFibreSpectrum seed ι A ψ (extendVec j.toRingHom z)) then
        (h.some.roots i).map (· ^ parameterExtensionDegree j z)
      else seed.eigenvalues A ψ j z i
    weightRank := fun {_} _ _ {_ _} A ψ t i w ↦
      if h : Nonempty (CompactFibreSpectrum seed ι A ψ t) then
        ((h.some.roots i).map (normalizedFrobeniusWeight (residueSize (parameterResidueField t)))).count w
      else seed.weightRank A ψ t i w }

local notation "closedData" => withClosedFibreSpectra (withCompactFibreSpectra seed ι) ι
local notation "allData" => withFinitePhaseSpectra (withAffineFibreSpectra (closedData))
local notation "realization" => ((allData).withBettiGraphRanks ι).withGeometricRanks ι

/-- Assembly on the shared realization requires only the residue spectra
surviving in each degree. Localization may join adjacent degrees. -/
theorem traceAndWeights_of_compactFibreSpectra
    (models : ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (A : Phase k m n) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → A.definedOver → (∃ b, A.bounded b) → ψ ≠ 1 → ∀ t : Vec (Alg k) m,
      (A.domain t).Infinite → ¬ UnitAffineFibre A t →
      zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain t)) ≠ A.domain t →
      Nonempty (CompactFibreSpectrum seed ι A ψ t)) :
    Claim.traceAndWeights (realization) := by
  apply (traceAndWeights_iff_infinitePhase (withAffineFibreSpectra (closedData)) ι).mpr
  intro k _ _ m n A ψ odd desc bound nt E _ _ _ _ j z inf
  let t := extendVec j.toRingHom z
  by_cases closed : zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain t)) = A.domain t
  · exact closedFibre_traceAndWeights A odd ι ψ (withCompactFibreSpectra seed ι) j z desc bound.choose_spec nt closed
  by_cases aff : UnitAffineFibre A t
  · exact affineFibre_traceAndWeights A ψ j z (closedData) ι inf desc odd nt aff
  have possible := models k m n A ψ odd desc bound nt t inf aff closed
  let M := possible.some
  have nf : ¬(A.definedOver ∧ (A.domain t).Finite) := fun h ↦ inf h.2
  have nc : ¬(ringChar k ≠ 2 ∧ A.definedOver ∧ (∃ b, A.bounded b) ∧ (A.domain t).Nonempty ∧
    zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain t)) = A.domain t) := fun h ↦ closed h.2.2.2.2
  have ev (i) : (realization).eigenvalues A ψ j z i = (M.roots i).map (· ^ parameterExtensionDegree j z) := by
    change (allData).eigenvalues A ψ j z i = _
    dsimp only [t] at nf aff nc possible
    simp only [withFinitePhaseSpectra,dite_eq_right nf,withAffineFibreSpectra,ite_eq_right aff,
      withClosedFibreSpectra,dite_eq_right nc,withCompactFibreSpectra,dite_eq_left possible]
    rfl
  have q : 1 < residueSize (parameterResidueField t) := by
    unfold residueSize
    exact_mod_cast Fintype.one_lt_card (α := parameterResidueField t)
  have ext : residueSize E = residueSize (parameterResidueField t) ^ parameterExtensionDegree j z := by
    unfold residueSize
    exact_mod_cast (parameterResidue_card_pow j z).symm
  constructor
  · intro i
    rw [ev,Multiset.card_map]
    refine ⟨M.card i,powerWeight q _ ext (M.weight i),?_,?_⟩
    · intro w
      change (allData).weightRank A ψ t i w = _
      simp only [withFinitePhaseSpectra,ite_eq_right nf,withAffineFibreSpectra,ite_eq_right aff,
        withClosedFibreSpectra,dite_eq_right nc,withCompactFibreSpectra,dite_eq_left possible]
      exact powerWeightCount q (parameterExtensionDegree_pos j z) ext (M.weight i) w
    · exact geometricGraphRanks_above_dimension _ ι A bound.choose_spec t odd ψ
        ((affineDim_mono (Set.subset_univ (A.domain t))).trans_eq (affineDim_univ n))
  · simp_rw [ev]
    exact M.trace E j z rfl

/-- Original coordinate models whose support is one principal open in its
closure already have a simultaneous arithmetic spectrum. -/
def PrincipalPhaseFibre (A : Phase k m n) (t : Vec (Alg k) m) : Prop :=
  Nonempty (ConstructiblePhaseModel (k := k) (A.domain t) (A.value t)) ∧
  Nonempty (ConstructiblePhaseModel (k := k) (A.domain t) (A.unit t)) ∧
  ∃ g : Poly (parameterResidueField t) n,
    ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain t)), z.val ∈ A.domain t ↔
      eval z.val (MvPolynomial.map (algebraMap (parameterResidueField t) (Alg k)) g) ≠ 0

def RemainingNonprincipalSpectra : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (m n : ℕ) (A : Phase k m n) (ψ : AddChar k ℂ),
    ringChar k ≠ 2 → A.definedOver → (∃ b, A.bounded b) → ψ ≠ 1 → ∀ t : Vec (Alg k) m,
    (A.domain t).Infinite → ¬ UnitAffineFibre A t →
    zeroLocus (Alg k) (vanishingIdeal (Alg k) (A.domain t)) ≠ A.domain t →
    ¬ PrincipalPhaseFibre A t → Nonempty (CompactFibreSpectrum seed ι A ψ t)

theorem traceAndWeights_of_nonprincipalSpectra (models : RemainingNonprincipalSpectra seed ι) :
    Claim.traceAndWeights (realization) := by
  apply traceAndWeights_of_compactFibreSpectra
  intro k _ _ m n A ψ odd desc size nt t inf na nc
  by_cases h : PrincipalPhaseFibre A t
  · obtain ⟨⟨M⟩,⟨U⟩,g,hg⟩ := h
    exact compactFibreSpectrum_principal seed ι A ψ t desc size.choose_spec M U g hg odd
  · exact models k m n A ψ odd desc size nt t inf na nc h

theorem referenceEtale_traceAndWeights_of_nonprincipalSpectra
    (models : RemainingNonprincipalSpectra seed geometricCoefficientEmbedding) :
    Claim.traceAndWeights referenceEtale :=
  referenceEtale_traceAndWeights_of_graph_exists
    ⟨_,traceAndWeights_of_nonprincipalSpectra seed geometricCoefficientEmbedding models⟩

end DimensionGrowth.Deligne
