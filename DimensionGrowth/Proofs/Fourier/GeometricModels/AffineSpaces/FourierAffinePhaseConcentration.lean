/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseAxisCompact
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero

/-! Concentration in degree one for the actual finite character sheaves on
integral affine curve models of geometric phase-line branches. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist
variable {K V : Type} [Field K] [CommRing V] [IsDomain V] [Algebra K V]

/-- Every proper compactification of a positive-dimensional affine domain
acquires a boundary point in the closure of the given open. -/
theorem positiveAffine_compactBoundary (dim : 0 < ringKrullDim V)
    (M : TauCeti.Compactification (Spec.algebraMap K V)) :
    ∃ x ∈ closure (Set.range M.j), x ∉ Set.range M.j := by
  by_contra! inside
  have : IsClosedImmersion M.j := IsClosedImmersion.of_isPreimmersion _
    (isClosed_of_closure_subset fun x hx ↦ inside x hx)
  have : IsProper (Spec.algebraMap K V) := M.obj.ι_π ▸ inferInstanceAs (IsProper (M.j ≫ M.p))
  have fin : IsFinite (Spec.algebraMap K V) := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩
  have : Module.Finite K V := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp fin)
  exact dim.ne' ((dimension_eq_of_integral_extension (R := K) (A := V)).trans (ringKrullDim_eq_zero_of_field K))

theorem affineCharacter_compactZero {k L : Type} [Field k] [Fintype k] [CommRing L] [Algebra k V]
    (dim : 0 < ringKrullDim V) (r : V) (M : TauCeti.Compactification (Spec.algebraMap K V)) (ψ : AddChar k L) :
    Subsingleton (compactCohomology M.j (characterSheaf r (finiteEtale_fibre k V r).1 ψ) 0) :=
  compactDegreeZero M.j (positiveAffine_compactBoundary dim M) _ (characterSheaf_isLocallyConstant _ _ ψ)

theorem FourierCurveTopGroups.concentrated {k : Type} [Field k] [Fintype k] [Algebra k V] {r : V}
    {M : TauCeti.Compactification (Spec.algebraMap K V)} (top : FourierCurveTopGroups (k := k) r M.j)
    (dim : 0 < ringKrullDim V) (L : Type) [Field L] [Finite L] [CharP L 2] (ψ : AddChar k L)
    (nt : ψ ≠ 1) (i : ℕ) (off : i ≠ 1) :
    Subsingleton (compactCohomology M.j (characterSheaf r (finiteEtale_fibre k V r).1 ψ) i) := by
  rcases i with _|(_|i)
  · exact affineCharacter_compactZero dim r M ψ
  · exact (off rfl).elim
  · exact top.1 L ψ nt i

end DimensionGrowth
