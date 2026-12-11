/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderCoordinateRanks

/-! Detect positive compact ranks of the original integral character diagram
on its finite quotients, with the compactification and degree fixed. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EtaleCompactSections EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem towerLimit_zero {C : Type*} [Category* C] [HasZeroMorphisms C]
    (D : ℕᵒᵖ ⥤ C) [HasLimit D] (zeros : ∀ N : ℕ, ∃ n ≥ N, IsZero (D.obj (op n))) :
    IsZero (limit D) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply limit.hom_ext
  intro j
  obtain ⟨n, le, z⟩ := zeros j.unop
  have h := limit.w D (homOfLE le).op
  rw [z.eq_of_tgt (limit.π D (op n)) 0, zero_comp] at h
  simpa using h.symm

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
variable {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (d : ℕ)

/-- A nonzero rational rank forces nonzero compact groups at every sufficiently
large precision in the prescribed diagram. -/
theorem orderSystemRank_detectsLevels (T : ℕᵒᵖ ⥤ EtaleLinearHom.ModSheaf X (O))
    (live : orderSystemRank ι ψ j d T ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ IsZero ((fourierCompactModuleFunctor j (O) d).obj (T.obj (op n))) := by
  by_contra! h
  let D := T ⋙ fourierCompactModuleFunctor j (O) d
  let E := ModuleCat.extendScalars.{0,0,0} (orderToCharacterField ι ψ)
  have z := E.map_isZero (towerLimit_zero D h)
  let := ModuleCat.isZero_iff_subsingleton.mp z
  exact live (Module.finrank_zero_of_subsingleton (M := E.obj (limit D)))

variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (s : A)
local notation "Xₛ" => Spec (CommRingCat.of A)
local notation "Λ" n:arg => characterOrderLevel ι ψ n
local notation "χ" n:arg => orderTraceCharacterLevel ι ψ k n
local notation "q" n:arg => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^n)
local notation "G" n:arg => ArtinSchreierTwist.characterSheaf s (ArtinSchreierTwist.finiteEtale_fibre k A s).1 (χ n)

/-- For the original trace character, detection takes place over the quotient
coefficient rings themselves, before restriction to the integral order. -/
theorem orderPhaseRank_detectsLevels (j : (Xₛ) ⟶ Y) [IsOpenImmersion j]
    (live : orderSystemRank ι ψ j d (orderTraceDiagram ι ψ k s) ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ IsZero ((fourierCompactModuleFunctor j (Λ n) d).obj (G n)) := by
  obtain ⟨N, h⟩ := orderSystemRank_detectsLevels ι ψ j d _ live
  refine ⟨N, fun n hn z ↦ h n hn ?_⟩
  let e := (compactRestrictionNatIso (q n) j d).app (G n)
  exact ((ModuleCat.restrictScalars.{0} (q n)).map_isZero z).of_iso e.symm

end DimensionGrowth.Fourier
