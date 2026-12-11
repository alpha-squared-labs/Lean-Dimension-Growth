/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencySupports
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! For a finite-output normal curve, degree two has fibrewise
codimension one and the original signed trace off this locus has
square-root size. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth.MovingRadical
open DimensionGrowth.Fourier Pencil

theorem curveFourierSupport (b : ℕ) : ∃ (B p₀ : ℕ) (C : ℝ), 0<C ∧
    ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k → ∀ (p n : ℕ) (T : Twists k p n 2)
      (ψ : AddChar k ℂ), ψ≠1 → T.size b → T.finiteFibres →
      (∀ z,dimAtMost (T.domain z) 1) →
      ∃ E : Set (Vec (Alg k) (p+2)), complexity E B ∧
        (∀ u : Vec (Alg k) p,codimAtLeast {w | Fin.append u w∈E} 1) ∧
        ∀ (z : Vec k (p+2)), ¬geomGrid E z →
          ‖extensionSum T.family (Algebra.ofId k (Alg k)) ψ z‖ ≤ C*residueSize k^(1/2:ℝ) := by
  obtain ⟨D,cx⟩ := fourier_rankSupport_complexity referenceEtale referenceEtale_fourier b
  obtain ⟨c,p₀,trace⟩ := extensionSum_of_geometricRank referenceEtale Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti b
  refine ⟨D,max 2 p₀,(c:ℝ)+1,by positivity,?_⟩
  intro k _ _ large p n T ψ nt size finite dims
  have odd := ne_of_gt ((le_max_left ..).trans_lt large)
  let E := {z : Vec (Alg k) (p+2) | referenceEtale.rank T.family ψ z 2≠0}
  have bounded := size.2.2.2.1
  refine ⟨E,cx k _ _ T.family ψ odd bounded nt _,?_,?_⟩
  · intro u
    rcases dims u with empty|⟨e,dim,small⟩
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w h ↦ h ?_)
      exact T.referenceEtale_rank_above_dimension size u w odd ψ
        (affineDim_le_of_dimAtMost (d:=0) (Or.inl empty)) (by decide)
    exact codim_subset Set.Subset.rfl (referenceEtale_ordinarySupport k p n 2 T ψ odd ⟨b,size⟩ finite nt u e 2 dim) (by omega)
  intro z good
  let ι := Algebra.ofId k (Alg k)
  let y := extendVec ι.toRingHom z
  have split : Fin.append (front (n:=2) y) (back (m:=p) y)=y := Fin.append_castAdd_natAdd
  have high (i : ℕ) (hi : 1 < i) : referenceEtale.rank T.family ψ y i=0 := by
    by_cases far : 2 < i
    · rw [←split]
      exact T.referenceEtale_rank_above_dimension size _ _ odd ψ (affineDim_le_of_dimAtMost (d:=1) (dims _)) far
    obtain rfl : i=2 := by omega
    exact not_ne_iff.mp good
  have bd := (trace k _ n T.family ψ ((le_max_right ..).trans_lt large) odd size.2.2.2.2 bounded nt k ι z).1 _ high
  simpa only [Nat.cast_one] using bd.trans (mul_le_mul_of_nonneg_right
    (show (c:ℝ)≤c+1 by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end DimensionGrowth.MovingRadical
