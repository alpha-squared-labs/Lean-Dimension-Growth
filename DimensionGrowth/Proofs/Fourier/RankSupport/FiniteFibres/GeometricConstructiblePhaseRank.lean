/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricOpenCurveStalk
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleTopSupport
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.GeometricBoundedPhaseSelector
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperStalkFiniteDimension

/-! A constructible polynomial phase determines the locus on its affine
closure and the phase class uniquely. Use the interior of that locus to
choose the cut functor before choosing projection charts or frequencies. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module Topology
namespace DimensionGrowth
open FourierConstructibleCurve EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {n : ℕ}
local notation "Ω" => Alg k
variable (S : Set (Vec (Alg k) n)) (v : Vec (Alg k) n → Alg k)
local notation "I" => vanishingIdeal Ω S
local notation "V₀" => Spec (.of (fourierComponentRing S))

variable {S v}

namespace ConstructiblePhaseModel
variable (M : ConstructiblePhaseModel (k := k) S v)

def interiorOpen : (V₀).Opens := ⟨interior M.locus,isOpen_interior⟩

def cut := (M.phaseChartSelector (R := Integral k) (𝟙 (V₀)))

instance : M.cut.Additive := (M.phaseChartSelector_spec (R := Integral k) (𝟙 (V₀))).1

omit [Fintype k] in
theorem cut_finite : FourierFiniteCut M.cut :=
  (M.phaseChartSelector_spec (R := Integral k) (𝟙 (V₀))).2.1

omit [Fintype k] in
theorem cut_stalks (F) : FourierConstructibleStalks (V := V₀) M.locus F (M.cut.obj F) :=
  ((M.phaseChartSelector_spec (R := Integral k) (𝟙 (V₀))).2.2.1 F).1

omit [Fintype k] in
theorem cut_interior (F) :
    Nonempty ((arithmeticPullback M.interiorOpen.ι (ModuleCat.{0} (Integral k))).obj (M.cut.obj F) ≅
      (arithmeticPullback M.interiorOpen.ι (ModuleCat.{0} (Integral k))).obj F) :=
  ((M.phaseChartSelector_spec (R := Integral k) (𝟙 (V₀))).2.2.1 F).2

omit [Fintype k] in
theorem cut_bounded {b : ℕ} (cx : complexity S b) :
    ∃ t : Finset (Poly Ω n), t.card ≤ BettiPhaseGraph.phaseSelectorBound n b ∧
      (∀ f ∈ t, f.totalDegree ≤ BettiPhaseGraph.phaseSelectorBound n b) ∧
      BettiPhaseGraph.decidesCut (I) (𝟙 (V₀)) M.cut t :=
  (M.phaseChartSelector_spec (R := Integral k) (𝟙 (V₀))).2.2.2 b cx

omit [Fintype k] in
theorem cut_restriction {U : Scheme.{0}} (j : U ⟶ V₀) [IsOpenImmersion j]
    (inside : Set.range j ⊆ M.locus) (F) :
    Nonempty ((arithmeticPullback j (ModuleCat.{0} (Integral k))).obj (M.cut.obj F) ≅
      (arithmeticPullback j (ModuleCat.{0} (Integral k))).obj F) := by
  have sub : Set.range j ⊆ (M.interiorOpen : Set (V₀)) := by
    change Set.range j ⊆ interior M.locus
    exact j.isOpenEmbedding.isOpen_range.interior_eq ▸ interior_mono inside
  exact ⟨fourierRestriction_insideOpen j M.interiorOpen sub
    (M.cut_interior F).some⟩

def compactModule (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    ModuleCat.{0} Coeff :=
  let x := M.inhabitedDomain.choose
  letI : Nontrivial (fourierComponentRing S) :=
    (evaluation S ⟨x,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  letI : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  letI := ((algebraMap Ω (fourierComponentRing S)).comp (algebraMap k Ω)).toAlgebra
  let model := fourierAmbientCoverModel (k := k) (K := Ω) M.phase
  let tower := fourierIntegralLevelDiagram (k := k) M.phase ⋙ M.cut ⋙
    fourierCompactModuleFunctor model.base.j (Integral k) i
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit tower)

end ConstructiblePhaseModel

/-- A common geometric rank. On higher-dimensional constructible polynomial
fibres in odd characteristic all degrees use the same cut, compactification
and coefficient embedding. Curves retain the explicit open compactification. -/
def geometricConstructiblePhaseRank (E : EtaleData) (ι : Coeff →+* ℂ) {p : ℕ}
    (A : Phase k p n) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ) : ℕ := by
  classical
  exact if h : (ringChar k ≠ 2 ∧ 1 < affineDim (A.domain z)) ∧
      (∀ x ∈ A.domain z, A.unit z x = 1) ∧ Nonempty (ConstructiblePhaseModel (k := k) (A.domain z) (A.value z))
    then finrank Coeff (h.2.2.some.compactModule h.1.1 ι ψ i)
    else (E.withGeometricOpenRanks ι).rank A ψ z i

def EtaleData.withGeometricRanks (E : EtaleData) (ι : Coeff →+* ℂ) : EtaleData :=
  { E.withGeometricOpenRanks ι with
    rank := geometricConstructiblePhaseRank E ι
    specialization := E.withGeometricPencilSpecialization.specialization }

theorem geometricRanks_fibre (E : EtaleData) (ι : Coeff →+* ℂ) : GeometricFibreRanks (E.withGeometricRanks ι) := by
  intro k _ _ p n A ψ z i
  rfl

theorem geometricRanks_low (E : EtaleData) (ι : Coeff →+* ℂ) {p : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ)
    (z : Vec Ω p) (i : ℕ) (small : affineDim (A.domain z) ≤ 1) :
    (E.withGeometricRanks ι).rank A ψ z i = (E.withGeometricOpenRanks ι).rank A ψ z i := by
  classical
  simp [EtaleData.withGeometricRanks,geometricConstructiblePhaseRank,not_lt.mpr small]

theorem geometricRanks_constructible (E : EtaleData) (ι : Coeff →+* ℂ) {p : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ)
    (z : Vec Ω p) (i : ℕ) (odd : ringChar k ≠ 2) (dim : 1 < affineDim (A.domain z))
    (unit : ∀ x ∈ A.domain z, A.unit z x = 1) (M : ConstructiblePhaseModel (k := k) (A.domain z) (A.value z)) :
    (E.withGeometricRanks ι).rank A ψ z i = finrank Coeff (M.compactModule odd ι ψ i) := by
  classical
  have h := And.intro (And.intro odd dim) (And.intro unit (Nonempty.intro M))
  simp only [EtaleData.withGeometricRanks,geometricConstructiblePhaseRank,dite_eq_left h]
  rw [Subsingleton.elim h.2.2.some M]

/-- The higher-dimensional untwisted branch also preserves the defining
compact module of each genuinely weighted geometric fibre. -/
theorem geometricRanks_kummer (E : EtaleData) (ι : Coeff →+* ℂ) {p : ℕ} (A : Phase k p n)
    (ψ : AddChar k ℂ) (z : Vec Ω p) (i : ℕ)
    (P : ConstructiblePhaseModel (k := k) (A.domain z) (A.value z))
    (U : ConstructiblePhaseModel (k := k) (A.domain z) (A.unit z))
    (nonzero : ∀ x ∈ A.domain z, A.unit z x ≠ 0) (odd : ringChar k ≠ 2)
    (nontrivial : ¬ ∀ x ∈ A.domain z, A.unit z x = 1) :
    (E.withGeometricRanks ι).rank A ψ z i = finrank Coeff (P.signCompactModule U nonzero odd ι ψ i) := by
  classical
  change geometricConstructiblePhaseRank E ι A ψ z i = _
  unfold geometricConstructiblePhaseRank
  split
  · rename_i h
    exact (nontrivial h.2.1).elim
  · exact geometricOpenRanks_kummer E ι A ψ z i P U nonzero odd nontrivial

end DimensionGrowth
