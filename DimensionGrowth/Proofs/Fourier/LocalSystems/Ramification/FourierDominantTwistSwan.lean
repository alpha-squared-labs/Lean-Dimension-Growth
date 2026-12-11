/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPolynomialTwistSwan

/-! A character whose Swan conductor exceeds that of the entire original
representation dominates its twist, even in the presence of wild inertia. -/
public noncomputable section
open Module MeasureTheory
open scoped ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist
  KloostermanPolynomialCover FixedSquareEllipticOpen

variable {F Ω S V : Type} [Field F] [Field Ω] [Algebra F Ω] [Field S]
  [AddCommGroup V] [Module S V] [FiniteDimensional S V]

/-- Strict inequality of Swan integrals yields a positive upper group
acting trivially on the original space and nontrivially on the character. -/
theorem exists_upper_trivial_nontrivial_of_swan_lt (O : ValuationSubring Ω)
    (ρ : Representation S (Gal(Ω/F)) V) (χ : Gal(Ω/F) →* Sˣ)
    (large : coefficientSwan O ρ < coefficientSwan O (characterLine χ)) :
    ∃ t : ℝ, 0 < t ∧ upperAt F O t ≤ ρ.ker ∧ ¬ upperAt F O t ≤ χ.ker := by
  classical
  by_contra! h
  apply large.not_ge
  apply lintegral_mono
  intro t
  by_cases pos : 0 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr pos),characterLine_fixedCodim]
    by_cases triv : upperAt F O t ≤ χ.ker
    · simp [triv]
    · have nz : ¬ upperAt F O t ≤ ρ.ker := fun a ↦ triv (h t pos a)
      have proper : Representation.invariants (ρ.comp (upperAt F O t).subtype) < ⊤ := by
        apply lt_top_iff_ne_top.mpr
        intro full
        apply nz
        intro g hg
        apply LinearMap.ext
        intro v
        exact (show v ∈ Representation.invariants (ρ.comp (upperAt F O t).subtype) from
          full ▸ Submodule.mem_top) ⟨g,hg⟩
      have dim := Submodule.finrank_lt_finrank_of_lt proper
      rw [finrank_top] at dim
      simp only [triv,ite_false,inertiaFixedCodim,Nat.cast_le]
      omega
  · simp [Set.mem_Ioi,pos]

/-- A scalar twist whose conductor exceeds that of the original stalk
has conductor equal to its rank times the conductor of the character. -/
theorem coefficientSwan_twist_of_swan_lt (O : ValuationSubring Ω)
    (ρ τ : Representation S (Gal(Ω/F)) V) (χ : Gal(Ω/F) →* Sˣ)
    (twist : ∀ g v, τ g v = (χ g : S) • ρ g v)
    (large : coefficientSwan O ρ < coefficientSwan O (characterLine χ)) :
    coefficientSwan O τ = finrank S V * coefficientSwan O (characterLine χ) := by
  classical
  obtain ⟨u,_,triv,active⟩ := exists_upper_trivial_nontrivial_of_swan_lt O ρ χ large
  have anti : Antitone (upperAt F O) := fun _ _ le ↦
    iInf_mono fun _ ↦ Subgroup.comap_mono (Subgroup.map_mono
      (TauCeti.IsLocalRing.upperRamificationGroup_antitone _ _ le))
  unfold coefficientSwan
  rw [← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr
  intro t
  by_cases pos : 0 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr pos),characterLine_fixedCodim]
    let H := upperAt F O t
    by_cases tame : H ≤ χ.ker
    · have le : u ≤ t := le_of_not_ge (fun h ↦ active ((anti h).trans tame))
      have unit : H ≤ ρ.ker := (anti le).trans triv
      have fixed : Representation.invariants (τ.comp H.subtype) = ⊤ := by
        apply top_unique
        intro v _ g
        change τ g.val v = v
        rw [twist,show ρ g.val = 1 from unit g.property,show χ g.val = 1 from tame g.property]
        simp
      change (inertiaFixedCodim τ H : ℝ≥0∞) = _ * ((if H ≤ χ.ker then 0 else 1 : ℕ) : ℝ≥0∞)
      have cod : inertiaFixedCodim τ H = 0 := by rw [inertiaFixedCodim,fixed,finrank_top,Nat.sub_self]
      simp [tame,cod]
    · have witness : ∃ g ∈ H, ρ g = 1 ∧ χ g ≠ 1 := by
        rcases le_total t u with h|h
        · obtain ⟨g,hg,ng⟩ := not_le_iff_exists_mem_notMem.mp active
          exact ⟨g,anti h hg,triv hg,ng⟩
        · obtain ⟨g,hg,ng⟩ := not_le_iff_exists_mem_notMem.mp tame
          exact ⟨g,hg,triv (anti h hg),ng⟩
      obtain ⟨g,hg,rg,cg⟩ := witness
      have fixed : Representation.invariants (τ.comp H.subtype) = ⊥ := by
        apply le_antisymm _ bot_le
        intro v hv
        have eq := hv ⟨g,hg⟩
        change τ g v = v at eq
        rw [twist,rg] at eq
        change (χ g : S) • v = v at eq
        exact (smul_eq_zero.mp (show ((χ g : S)-1) • v = 0 by rw [sub_smul,one_smul,eq,sub_self])).resolve_left
          (sub_ne_zero.mpr (fun a ↦ cg (Units.ext a)))
      change (inertiaFixedCodim τ H : ℝ≥0∞) = _ * ((if H ≤ χ.ker then 0 else 1 : ℕ) : ℝ≥0∞)
      have cod : inertiaFixedCodim τ H = finrank S V := by rw [inertiaFixedCodim,fixed,finrank_bot,Nat.sub_zero]
      simp [tame,cod]
  · simp [Set.mem_Ioi,pos]

end DimensionGrowth.Fourier
