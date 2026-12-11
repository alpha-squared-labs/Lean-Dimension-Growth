/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierDecompositionRestriction
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.ValuationSubring
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Inertia at prolongations of a geometric place. A relation with a
unit coefficient remains nonzero after reduction, so the residue
extension of an algebraic field extension is algebraic. -/

@[expose] public noncomputable section
open IsLocalRing Polynomial
namespace DimensionGrowth.Fourier

variable {F L : Type*} [Field F] [Field L] [Algebra F L] (O : ValuationSubring L)
local notation "A" => O.comap (algebraMap F L)

/-- Inclusion of the restricted valuation ring into the upper ring. -/
def placeInclusion : A →+* O :=
  (algebraMap F L).restrict A O fun _ hx ↦ hx

instance : IsLocalHom (placeInclusion O (F := F)) :=
  O.isLocalHom_restrict (algebraMap F L) rfl

/-- Every upper residue is algebraic over the residue of the restricted
valuation. This also applies to infinite algebraic extensions. -/
theorem placeResidueMap_isIntegral [Algebra.IsAlgebraic F L] :
    (ResidueField.map (placeInclusion (F := F) O)).IsIntegral := by
  let f := placeInclusion (F := F) O
  let φ := ResidueField.map f
  let := φ.toAlgebra
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective y
  obtain ⟨P, ⟨i, hi⟩, hp⟩ := (A).exists_coeff_eq_one_and_aeval_eq_zero
    (Algebra.IsAlgebraic.isAlgebraic (x : L) (R := F))
  apply IsAlgebraic.isIntegral
  refine ⟨P.map (residue (A)), fun h ↦ ?_, ?_⟩
  · have := congrArg (fun Q : (ResidueField (A))[X] ↦ Q.coeff i) h
    simp [coeff_map, hi] at this
  · have ringZero : P.eval₂ f x = 0 := by
      apply O.toSubring.subtype_injective
      rw [hom_eval₂, map_zero]
      exact hp
    change (P.map (residue (A))).eval₂ φ (residue O x) = 0
    rw [eval₂_map]
    exact (hom_eval₂ P f (residue O) x).symm.trans (by rw [ringZero, map_zero])

/-- At a place with algebraically closed residue field, the full
decomposition group acts trivially on the upper residue field. -/
theorem inertia_eq_top_of_closed_residue [Algebra.IsAlgebraic F L]
    [IsAlgClosed (ResidueField (A))] : O.inertiaSubgroup F = ⊤ := by
  let f := placeInclusion (F := F) O
  have onto := (IsAlgClosed.ringHom_bijective_of_isIntegral _
    (placeResidueMap_isIntegral (F := F) O)).surjective
  apply eq_top_iff.mpr
  intro g _
  suffices fixResidues : ∀ x : O, residue O (g • x) = residue O x by
    simpa [ValuationSubring.inertiaSubgroup, RingEquiv.ext_iff, residue_surjective.forall] using fixResidues
  intro x
  obtain ⟨b, hb⟩ := onto (residue O x)
  obtain ⟨a, rfl⟩ := residue_surjective b
  change residue O (f a) = residue O x at hb
  have fixed : g • f a = f a := Subtype.ext ((g : Gal(L/F)).commutes (a : F))
  rw [ResidueField.residue_smul, ← hb, ← ResidueField.residue_smul, fixed]

end DimensionGrowth.Fourier
