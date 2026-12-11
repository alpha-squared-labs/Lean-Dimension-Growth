/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPatternRestriction
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiConstructibleCoefficients

/-! Canonical locally closed subschemes for all outcomes of finitely
many source opens, including inconsistent and empty profiles. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Topology
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {m : ℕ} (W : Fin m → X.Opens) (v : Fin m → Bool)

def patternRetainedOpen : X.Opens :=
  ⟨{x | ∀ i, v i = true → x ∈ W i}, by
    have eq : {x : X | ∀ i, v i = true → x ∈ W i} = ⋂ i, if v i = true then (W i : Set X) else Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      exact forall_congr' fun i ↦ by by_cases h : v i = true <;> simp [h]
    rw [eq]
    exact isOpen_iInter_of_finite fun i ↦ by split <;> first | exact (W i).isOpen | exact isOpen_univ⟩

def patternRetainedClosed : TopologicalSpace.Closeds X :=
  ⟨{x | ∀ i, v i = false → x ∉ W i}, by
    have eq : {x : X | ∀ i, v i = false → x ∉ W i} = ⋂ i, if v i = false then (W i : Set X)ᶜ else Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      exact forall_congr' fun i ↦ by by_cases h : v i = false <;> simp [h]
    rw [eq]
    exact isClosed_iInter fun i ↦ by split <;> first | exact (W i).isOpen.isClosed_compl | exact isClosed_univ⟩

abbrev patternClosedIdeal := Scheme.IdealSheafData.vanishingIdeal (patternRetainedClosed W v)
abbrev patternInterior := (patternClosedIdeal W v).subschemeι ⁻¹ᵁ patternRetainedOpen W v

abbrev testStratum := (patternInterior W v).toScheme

def testStratumImmersion : testStratum W v ⟶ X := (patternInterior W v).ι ≫ (patternClosedIdeal W v).subschemeι

instance : IsImmersion (testStratumImmersion W v) :=
  inferInstanceAs (IsImmersion ((patternInterior W v).ι ≫ (patternClosedIdeal W v).subschemeι))


instance [TopologicalSpace.NoetherianSpace X] : TopologicalSpace.NoetherianSpace (testStratum W v) :=
  (IsPreimmersion.isEmbedding (testStratumImmersion W v)).isInducing.noetherianSpace

instance [IsNoetherian X] : IsNoetherian (testStratum W v) := by
  have : LocallyOfFiniteType (testStratumImmersion W v) := IsImmersion.instLocallyOfFiniteType _
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian (testStratumImmersion W v) }

/-- The range is the specified profile on all prime points. -/
theorem testStratum_range (x : X) : x ∈ Set.range (testStratumImmersion W v) ↔ ∀ i, x ∈ W i ↔ v i = true := by
  change x ∈ Set.range ((patternInterior W v).ι ≫ (patternClosedIdeal W v).subschemeι).base ↔ _
  rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Scheme.Opens.range_ι]
  change x ∈ (patternClosedIdeal W v).subschemeι '' ((patternClosedIdeal W v).subschemeι ⁻¹' (patternRetainedOpen W v : Set X)) ↔ _
  rw [Set.image_preimage_eq_inter_range,Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
  change ((∀ i, v i = true → x ∈ W i) ∧ (∀ i, v i = false → x ∉ W i)) ↔ _
  constructor
  · intro h i
    cases eq : v i
    · exact ⟨fun hmem ↦ (h.2 i eq hmem).elim,fun h ↦ Bool.noConfusion h⟩
    · exact ⟨fun _ ↦ rfl,fun _ ↦ h.1 i eq⟩
  · intro h
    exact ⟨fun i ↦ (h i).2,fun i hi hx ↦ Bool.noConfusion (hi.symm.trans ((h i).1 hx))⟩

end DimensionGrowth.BettiPhaseGraph
