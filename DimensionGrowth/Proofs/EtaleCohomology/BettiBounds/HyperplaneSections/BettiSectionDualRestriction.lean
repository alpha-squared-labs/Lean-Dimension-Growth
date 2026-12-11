/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionLocalTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTraceFlag
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Weak Lefschetz on ordinary cohomology of the dual sheaf and the
compact Poincaré pairings give the maps on complementary compact rows.
Frobenius traces are read on graph charts over the fields of definition. -/
@[expose] public noncomputable section
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
open scoped Classical

structure SectionRestrictionGeometry {k : Type} [Field k] [Fintype k] (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)]
    {K : Type} [Field K] (ι : K →+* ℂ) (N D : ℕ) (signed : Bool) (localEmbedding : Coeff →+* ℂ) (compact : ℤ → ℕ) where
  row : ℕ → SectionFrobeniusRow K
  ordinary : ℕ → ℕ → ModuleCat.{1} K
  pairing (d i : ℕ) : 0 < d → d ≤ N → i ≤ d →
    (row d).group i ≃ₗ[K] Module.Dual K (ordinary d i)
  top (i : ℕ) : i ≤ N → compact (2*(N:ℤ)-i) = (row N).rank i
  curveStalk : ordinary 1 0 →ₗ[K] K
  curveStalk_injective : Function.Injective curveStalk
  restriction (d : ℕ) : 0 < d → d < N → ∀ i ≤ d,
    ∃ g : ordinary (d+1) i →ₗ[K] ordinary d i, Function.Injective g
  sectionTrace (d : ℕ) : 0 < d → d ≤ N →
    ∃ (M : IntermediateField L (Alg k)) (_ : FiniteDimensional L M) (_ : Fintype M)
      (P : AffineFlagPhase M d (N-d)), P.phase.totalDegree ≤ D ∧ P.marked.isSome = signed ∧
        ∃ odd : ringChar M ≠ 2, ∀ n : ℕ, (row d).trace ι d (n+1) =
          P.extensionStalkSum localEmbedding (extendChar (E:=M) (extendChar (E:=L) ψ)) odd n

namespace SectionRestrictionGeometry
variable {k L K : Type} [Field k] [Fintype k] {ψ : AddChar k ℂ} [Field L] [Fintype L]
    [Algebra k L] [Algebra L (Alg k)] [Field K] {ι : K →+* ℂ} {N D : ℕ}
    {signed : Bool} {localEmbedding : Coeff →+* ℂ} {compact : ℤ → ℕ}
    (F : SectionRestrictionGeometry ψ L ι N D signed localEmbedding compact)

def toTraceFlag (pos : 0 < N)
    (amp : ∀ q : ℤ, q < N ∨ 2*(N:ℤ)<q → compact q=0) :
    SectionTraceFlag ψ L ι N D signed compact where
  row := F.row
  amplitude := amp
  top := F.top
  curve := by
    let e := F.pairing 1 0 (by decide) pos (by decide)
    have := FiniteDimensional.of_injective F.curveStalk F.curveStalk_injective
    change Module.finrank K ((F.row 1).group 0) ≤ 1
    rw [e.finrank_eq,Subspace.dual_finrank_eq]
    simpa using LinearMap.finrank_le_finrank_of_injective F.curveStalk_injective
  restriction d dp lt i le := by
    obtain ⟨g,inj⟩ := F.restriction d dp lt i le
    let e := F.pairing d i dp lt.le le
    let b := (F.pairing (d+1) i (by omega) lt (by omega)).symm
    exact ⟨b.toLinearMap ∘ₗ g.dualMap ∘ₗ e.toLinearMap,
      b.surjective.comp ((LinearMap.dualMap_surjective_of_injective inj).comp e.surjective)⟩
  sectionTrace d dp le := by
    obtain ⟨M,fd,ft,P,deg,marked,odd,trace⟩ := F.sectionTrace d dp le
    exact ⟨M,fd,ft,P.restricted,P.marked,P.restricted_degree.trans deg,marked,
      fun n ↦ (trace n).trans ((P.extensionStalkSum_eq localEmbedding _ odd n).trans (P.extensionSum_eq _ n))⟩

end SectionRestrictionGeometry
end DimensionGrowth.BettiPhaseGraph
