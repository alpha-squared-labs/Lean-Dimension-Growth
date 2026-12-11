/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierReducedPolynomialConductor
import TauCeti.RingTheory.Valuation.RamificationGroup

/-! Absolute Swan conductors of polynomial twists of a finite-dimensional generic stalk. -/

public noncomputable section

open Module MeasureTheory Polynomial
open scoped ENNReal WithZero

namespace DimensionGrowth.Fourier

open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist
open KloostermanPolynomialCover FixedSquareEllipticOpen

variable {F Ω S V : Type} [Field F] [Field Ω] [Algebra F Ω] [Field S]
  [AddCommGroup V] [Module S V] [FiniteDimensional S V]

/-- A scalar twist increases the absolute Swan conductor by at most the
rank times the absolute conductor of its character at the same place. -/
theorem coefficientSwan_twist_le (O : ValuationSubring Ω)
    (ρ τ : Representation S (Gal(Ω/F)) V) (χ : Gal(Ω/F) →* Sˣ)
    (twist : ∀ g v, τ g v = (χ g : S) • ρ g v) :
    coefficientSwan O τ ≤ coefficientSwan O ρ +
      finrank S V * coefficientSwan O (characterLine χ) := by
  classical
  let integrand {W : Type} [AddCommGroup W] [Module S W]
      (σ : Representation S (Gal(Ω/F)) W) :=
    (Set.Ioi (0 : ℝ)).indicator fun u ↦ (inertiaFixedCodim σ (upperAt F O u) : ℝ≥0∞)
  have measurable : Measurable (integrand ρ) := by
    apply Measurable.indicator _ measurableSet_Ioi
    apply Antitone.measurable
    intro u v le
    have sub : upperAt F O v ≤ upperAt F O u :=
      iInf_mono fun _ ↦ Subgroup.comap_mono (Subgroup.map_mono
        (TauCeti.IsLocalRing.upperRamificationGroup_antitone _ _ le))
    have fixed : Representation.invariants (ρ.comp (upperAt F O u).subtype) ≤
        Representation.invariants (ρ.comp (upperAt F O v).subtype) :=
      fun _ h g ↦ h ⟨g.val, sub g.property⟩
    exact Nat.cast_le.mpr (Nat.sub_le_sub_left (Submodule.finrank_mono fixed) _)
  change (∫⁻ u, integrand τ u) ≤ (∫⁻ u, integrand ρ u) +
    (finrank S V : ℝ≥0∞) * ∫⁻ u, integrand (characterLine χ) u
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left measurable]
  apply lintegral_mono
  intro u
  by_cases hu : 0 < u
  · simp only [integrand, Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
    have bound := inertiaFixedCodim_twist ρ τ χ twist (upperAt F O u)
    rw [characterLine_fixedCodim]
    by_cases h : upperAt F O u ≤ χ.ker
    · simpa [h] using (Nat.cast_le (α := ℝ≥0∞)).mpr bound
    · simpa [h] using (Nat.cast_le (α := ℝ≥0∞)).mpr bound
  · simp [integrand, Set.mem_Ioi, hu]

omit [FiniteDimensional S V] in
/-- When the original stalk is tame, every nontrivial positive upper
group of the character moves the entire twisted stalk. -/
theorem coefficientSwan_twist_of_tame (O : ValuationSubring Ω)
    (ρ τ : Representation S (Gal(Ω/F)) V) (χ : Gal(Ω/F) →* Sˣ)
    (twist : ∀ g v, τ g v = (χ g : S) • ρ g v)
    (tame : ∀ t : ℝ, 0 < t → upperAt F O t ≤ ρ.ker) :
    coefficientSwan O τ = finrank S V * coefficientSwan O (characterLine χ) := by
  classical
  unfold coefficientSwan
  rw [← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr
  intro t
  by_cases pos : 0 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr pos), characterLine_fixedCodim]
    let I := upperAt F O t
    have action (g : I) (v : V) : τ g.val v = (χ g.val : S) • v := by
      rw [twist, show ρ g.val = 1 from tame t pos g.property]
      rfl
    by_cases trivial : I ≤ χ.ker
    · have fixed : Representation.invariants (τ.comp I.subtype) = ⊤ := by
        apply top_unique
        intro v _ g
        change τ g.val v = v
        rw [action, show χ g.val = 1 from trivial g.property, Units.val_one, one_smul]
      have cod : inertiaFixedCodim τ I = 0 := by rw [inertiaFixedCodim, fixed, finrank_top, Nat.sub_self]
      change (inertiaFixedCodim τ I : ℝ≥0∞) = (finrank S V : ℝ≥0∞) * ((if I ≤ χ.ker then 0 else 1 : ℕ) : ℝ≥0∞)
      simp [cod, trivial]
    · obtain ⟨g, hg, nontrivial⟩ := not_le_iff_exists_mem_notMem.mp trivial
      have ne : (χ g : S) ≠ 1 := fun he ↦ nontrivial (Units.ext he)
      have fixed : Representation.invariants (τ.comp I.subtype) = ⊥ := by
        apply le_antisymm _ bot_le
        intro v hv
        change v = 0
        have eq : (χ g : S) • v = v := (action ⟨g,hg⟩ v).symm.trans (hv ⟨g,hg⟩)
        exact (smul_eq_zero.mp (show ((χ g : S)-1) • v = 0 by rw [sub_smul, one_smul, eq, sub_self])).resolve_left
          (sub_ne_zero.mpr ne)
      have cod : inertiaFixedCodim τ I = finrank S V := by rw [inertiaFixedCodim, fixed, finrank_bot, Nat.sub_zero]
      change (inertiaFixedCodim τ I : ℝ≥0∞) = (finrank S V : ℝ≥0∞) * ((if I ≤ χ.ker then 0 else 1 : ℕ) : ℝ≥0∞)
      simp [cod, trivial]
  · simp [Set.mem_Ioi, pos]

omit [FiniteDimensional S V] in
/-- If the character is trivial on positive upper inertia, twisting
preserves the conductor of the original representation at that place. -/
theorem coefficientSwan_twist_of_tameCharacter (O : ValuationSubring Ω)
    (ρ τ : Representation S (Gal(Ω/F)) V) (χ : Gal(Ω/F) →* Sˣ)
    (twist : ∀ g v, τ g v = (χ g : S) • ρ g v)
    (tame : ∀ t : ℝ, 0 < t → upperAt F O t ≤ χ.ker) :
    coefficientSwan O τ = coefficientSwan O ρ := by
  classical
  apply lintegral_congr
  intro t
  by_cases pos : 0 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr pos)]
    let I := upperAt F O t
    have he : τ.comp I.subtype = ρ.comp I.subtype := by
      ext g v
      change τ g.val v = ρ g.val v
      rw [twist, show χ g.val = 1 from tame t pos g.property, Units.val_one, one_smul]
    exact congrArg (fun σ : Representation S I V ↦
      ((finrank S V - finrank S (Representation.invariants σ) : ℕ) : ℝ≥0∞)) he
  · simp [Set.mem_Ioi, pos]

/-- Positive absolute Swan conductor supplies an element of a positive
upper group on which the character acts nontrivially. -/
theorem exists_wildCharacter_of_swan_ne_zero (O : ValuationSubring Ω) (χ : Gal(Ω/F) →* Sˣ)
    (positive : coefficientSwan O (characterLine χ) ≠ 0) :
    ∃ (t : ℝ) (g : Gal(Ω/F)), 0 < t ∧ g ∈ upperAt F O t ∧ χ g ≠ 1 := by
  classical
  by_contra! trivial
  apply positive
  unfold coefficientSwan
  rw [← lintegral_zero (μ := volume) (α := ℝ)]
  apply lintegral_congr
  intro t
  by_cases h : 0 < t
  · have ker : upperAt F O t ≤ χ.ker := fun g hg ↦ trivial t g h hg
    simp [Set.mem_Ioi, h, characterLine_fixedCodim, ker]
  · simp [Set.mem_Ioi, h]

/-- On any coordinate-punctured projective line a polynomial twist of
degree at most `d` increases the total Swan conductor by at most rank
times `d`, including in characteristic dividing the degree. -/
theorem polynomialTwist_swan_sum_le {k K : Type} [Field k] [Fintype k]
    [Field K] [IsAlgClosed K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] (ψ : AddChar k S) (P : Polynomial K) {z : GenericPoint K}
    (root : z^Fintype.card k-z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (ρ τ : Representation S (GeometricGroup K) V)
    (twist : ∀ g v, τ g v = (character ψ root g : S) • ρ g v)
    (T : Finset (Point K 2)) (O : T → ValuationSubring (GenericPoint K))
    (above : ∀ x : T, (O x).comap (algebraMap (RatFunc K) (GenericPoint K)) =
      (parameterPlace x.val).valuationSubring) :
    ∑ x : T, coefficientSwan (O x) τ ≤
      (∑ x : T, coefficientSwan (O x) ρ) + (finrank S V : ℝ≥0∞) * P.natDegree := by
  classical
  calc
    _ ≤ ∑ x : T, (coefficientSwan (O x) ρ +
        finrank S V * coefficientSwan (O x) (characterLine (character ψ root))) :=
      Finset.sum_le_sum fun x _ ↦ coefficientSwan_twist_le (O x) ρ τ _ twist
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add_right (mul_le_mul_right (polynomialCharacterSwan_sum_le ψ P root T O above) _) _

omit [FiniteDimensional S V] in
/-- The conductor on a tame stalk is its rank times the reduced pole
order, for every prolongation of infinity. -/
theorem polynomialTwist_swan_of_tame {k K : Type} [Field k] [Fintype k]
    [Field K] [IsAlgClosed K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] (ψ : AddChar k S) (nt : ψ ≠ 1) (P : Polynomial K) {z : GenericPoint K}
    (root : z^Fintype.card k-z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (ρ τ : Representation S (GeometricGroup K) V)
    (twist : ∀ g v, τ g v = (character ψ root g : S) • ρ g v) :
    ∃ m ≤ P.natDegree, (m = 0 ∨ p.Coprime m) ∧ ∀ O : ValuationSubring (GenericPoint K),
      O.comap (algebraMap (RatFunc K) (GenericPoint K)) = (infinity K).valuationSubring →
      (∀ t : ℝ, 0 < t → upperAt (RatFunc K) O t ≤ ρ.ker) →
      coefficientSwan O τ = (finrank S V : ℝ≥0∞) * m := by
  obtain ⟨m, bound, reduced, value⟩ := polynomialCharacterSwan_reducedDegree ψ nt P root
  exact ⟨m, bound, reduced, fun O over tame ↦
    (coefficientSwan_twist_of_tame O ρ τ _ twist tame).trans (congrArg _ (value O over))⟩

omit [FiniteDimensional S V] in
/-- Twisting by a polynomial phase preserves the whole Swan conductor
of any generic stalk at every finite geometric place. -/
theorem polynomialTwist_swan_at_finite {k K : Type} [Field k] [Fintype k]
    [Field K] [Algebra k K] (ψ : AddChar k S) (P : Polynomial K) {z : GenericPoint K}
    (root : z^Fintype.card k-z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (ρ τ : Representation S (GeometricGroup K) V)
    (twist : ∀ g v, τ g v = (character ψ root g : S) • ρ g v)
    (v : Valuation (RatFunc K) ℤᵐ⁰) [v.IsTrivialOn K] (finite : ¬ v.IsEquiv (infinity K))
    (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = v.valuationSubring) :
    coefficientSwan O τ = coefficientSwan O ρ := by
  apply coefficientSwan_twist_of_tameCharacter O ρ τ _ twist
  intro t pos
  have ker := polynomialCharacter_finiteInertia ψ P root v finite O above
  rw [← upperAt_zero_eq_inertia] at ker
  exact le_trans (iInf_mono fun _ ↦ Subgroup.comap_mono (Subgroup.map_mono
    (TauCeti.IsLocalRing.upperRamificationGroup_antitone _ _ pos.le))) ker

end DimensionGrowth.Fourier
