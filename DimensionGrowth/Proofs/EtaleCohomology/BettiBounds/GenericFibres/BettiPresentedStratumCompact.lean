/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiReducedPatternPresentation
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialTestStrata
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialTestStrata
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiStratifiedRankSum
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiStratifiedRankSum

/-! Compact ranks on a graph stratum computed on its reduced bounded
affine equation model. Both compactifications are taken in the same
ambient proper scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients EndpointOrthogonality
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
variable (S : Set (Vec K n)) {X : Scheme.{0}} (j : X ⟶ Spec (.of (fourierComponentRing S)))
variable (t : Finset (Poly K n)) (v : Fin t.card → Bool)
local notation "z" => polynomialVanishingProfile t v
local notation "W" => polynomialTestOpens S j t

omit [IsAlgClosed K] in
private theorem profile_mem (f : t) : f.val ∈ (z) ↔ v (t.equivFin f) = false := by
  classical
  unfold polynomialVanishingProfile
  constructor
  · rintro h
    obtain ⟨g,hg,e⟩ := Finset.mem_image.mp h
    exact (Subtype.ext e : g = f) ▸ (Finset.mem_filter.mp hg).2
  · exact fun h ↦ Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_attach ..,h⟩,rfl⟩

omit [IsAlgClosed K] in
private theorem profile_at (x : X) :
    primePattern S t (j x) = (z) ↔ ∀ i, x ∈ (W) i ↔ v i = true := by
  constructor
  · intro eq i
    let f := t.equivFin.symm i
    have on : f.val ∈ primePattern S t (j x) ↔ f.val ∈ (z) := eq ▸ Iff.rfl
    rw [profile_mem,Equiv.apply_symm_apply] at on
    change f.val ∈ t.filter _ ↔ _ at on
    rw [Finset.mem_filter,and_iff_right f.property] at on
    change (Ideal.Quotient.mk _ f.val ∉ (j x).asIdeal) ↔ v i = true
    cases h : v i <;> simp_all
  · intro dec
    ext f
    by_cases ht : f ∈ t
    · let g : t := ⟨f,ht⟩
      let i := t.equivFin g
      have on := dec i
      change (Ideal.Quotient.mk _ (t.equivFin.symm i).val ∉ (j x).asIdeal) ↔ v i = true at on
      change f ∈ t.filter _ ↔ g.val ∈ (z)
      rw [Finset.mem_filter,and_iff_right ht,profile_mem]
      have back : t.equivFin.symm i = g := t.equivFin.symm_apply_apply g
      rw [back] at on
      cases h : v i <;> simp_all [i,g]
    · have off : f ∉ (z) := fun h ↦ ht ((polynomialStratum_pattern S j t v).1 h)
      simp [primePattern,ht,off]

variable [IsOpenImmersion j]
variable (inside : {p | primePattern S t p = polynomialVanishingProfile t v} ⊆ Set.range j)
variable (admitted : ∀ x, zeroPattern t x = polynomialVanishingProfile t v → x ∈ S)
local notation "r" => reducedPatternMap t (z) S (polynomialStratum_pattern S j t v).1 admitted
local notation "a" => Spec.map (CommRingCat.ofHom (r).toRingHom)

omit [IsOpenImmersion j] in
include t v admitted inside in
private theorem lands : Set.range (a) ⊆ Set.range j := by
  change Set.range (PrimeSpectrum.comap (r).toRingHom) ⊆ _
  rw [reducedPatternMap_range]
  exact inside

/-- The reduced equation model in one inverse coordinate, mapped to
the original coefficient chart. -/
@[no_expose] def presentedStratumImmersion := IsOpenImmersion.lift j (a) (lands S j t v inside admitted)
local notation "u" => presentedStratumImmersion S j t v inside admitted

theorem presentedStratum_fac : (u) ≫ j = (a) := IsOpenImmersion.lift_fac ..

instance presentedStratum_isImmersion : IsImmersion (u) := by
  have : IsImmersion ((u) ≫ j) := (presentedStratum_fac S j t v inside admitted) ▸ inferInstance
  exact IsImmersion.of_comp _ j

instance presentedStratum_comp_quasiCompact [TopologicalSpace.NoetherianSpace X]
    {Y : Scheme.{0}} (i : X ⟶ Y) : QuasiCompact ((u) ≫ i) := by
  have := (IsPreimmersion.isEmbedding (u)).isInducing.noetherianSpace
  exact quasiCompact_of_noetherianSpace_source _

theorem presentedStratum_range (x : X) : x ∈ Set.range (u) ↔ ∀ i, x ∈ (W) i ↔ v i = true := by
  rw [← profile_at S j t v]
  have eq := reducedPatternMap_range t (z) S (polynomialStratum_pattern S j t v).1 admitted
  change Set.range (a) = _ at eq
  have fac (y) : j ((u) y) = (a) y :=
    congrArg (fun g : Spec (.of (Poly K (n+1) ⧸ (patternIdeal t (z)).radical)) ⟶ Spec (.of (fourierComponentRing S)) ↦ g y) (presentedStratum_fac S j t v inside admitted)
  constructor
  · rintro ⟨y,rfl⟩
    change j ((u) y) ∈ {p | primePattern S t p = (z)}
    rw [← eq]
    exact ⟨y,(fac y).symm⟩
  · intro h
    obtain ⟨y,hy⟩ := (show j x ∈ Set.range (a) from eq.symm ▸ h)
    exact ⟨y,(IsPreimmersion.isEmbedding j).injective ((fac y).trans hy)⟩

variable {k : Type} [Field k] [Fintype k] [TopologicalSpace.NoetherianSpace X]
variable {f : X ⟶ Spec (.of K)} (C : TauCeti.Compactification f) (D : ℕᵒᵖ ⥤ ModSheaf X (Integral k))
local notation "pb" g:arg => arithmeticPullback g (ModuleCat.{0} (Integral k))
local notation "H" g:arg d:arg => fourierCompactModuleFunctor g (Integral k) d
local notation "s" => testStratumImmersion (W) v

/-- The uncut compact rank on the canonical test stratum equals the
rank on the reduced equation model, with the original transition maps
and the specified additive-character specialization. -/
theorem uncutStratumRank_eq_presented (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    uncutStratumRank (W) C D v d ι ψ = finrank Coeff ((ModuleCat.extendScalars (specialize k ι ψ)).obj
      (limit ((D ⋙ pb (u)) ⋙ H ((u) ≫ C.j).toImage d))) := by
  have : QuasiCompact ((s) ≫ C.j) := quasiCompact_of_noetherianSpace_source _
  let e := (patternStratumCompact C.j (s) (W) v (testStratum_range (W) v) D (𝟭 _) d).symm ≪≫
    patternStratumCompact C.j (u) (W) v (presentedStratum_range S j t v inside admitted) D (𝟭 _) d
  unfold uncutStratumRank
  exact ((ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso e)).toLinearEquiv.finrank_eq

end DimensionGrowth.BettiPhaseGraph
