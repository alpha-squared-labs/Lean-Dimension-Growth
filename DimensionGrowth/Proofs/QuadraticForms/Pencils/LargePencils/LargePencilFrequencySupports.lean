/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceComparisons
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportStrata
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceInput
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The two normal-frequency support estimates used at widths seven and
eight, with the actual quadratic unit and the original extension trace. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.Pencil
open DimensionGrowth.Fourier

/-- Exceptional-frequency sets and trace bounds for finite-output plane charts
of size at most `b` over finite fields above a common characteristic threshold. -/
def normalFrequencyBounds (b : ℕ) : Prop := ∃ (B p₀ : ℕ) (C : ℝ), 0<C ∧
    ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k → ∀ (p n : ℕ) (T : Twists k p n 2)
      (ψ : AddChar k ℂ), ψ≠1 → T.size b → T.finiteFibres →
      (∀ z,dimAtMost (T.domain z) 2) → ∀ j : ℕ, 1≤j → j≤2 →
      ∃ E : Set (Vec (Alg k) (p+2)), complexity E B ∧
        (∀ u : Vec (Alg k) p,codimAtLeast {w | Fin.append u w∈E} j) ∧
        ∀ (z : Vec k (p+2)), ¬geomGrid E z →
          ‖extensionSum T.family (Algebra.ofId k (Alg k)) ψ z‖ ≤ C*residueSize k^(((j:ℝ)+1)/2)

/-- For a finite-output plane chart, the degree-three-or-four support
has codimension one and the degree-four support has codimension two.
Their complements bound the signed trace on the original finite grid. -/
theorem regularPlane_frequencySupports (b : ℕ) : normalFrequencyBounds b := by
  obtain ⟨D,cx⟩ := fourier_rankSupport_complexity referenceEtale referenceEtale_fourier b
  obtain ⟨c,p₀,trace⟩ := extensionSum_of_geometricRank referenceEtale Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti b
  refine ⟨D+D,max 2 p₀,(c:ℝ)+1,by positivity,?_⟩
  intro k _ _ large p n T ψ nt size finite dims j pos two
  have odd := ne_of_gt ((le_max_left ..).trans_lt large)
  let R (i : ℕ) := {z : Vec (Alg k) (p+2) | referenceEtale.rank T.family ψ z i≠0}
  have bounded := size.2.2.2.1
  have geom (u : Vec (Alg k) p) := affineDim_le_of_dimAtMost (d:=2) (dims u)
  have cod (i : ℕ) (large : 2+j ≤ i) (u : Vec (Alg k) p) : codimAtLeast {w | Fin.append u w∈R i} j := by
    rcases dims u with empty | ⟨e,dim,small⟩
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w h ↦ h ?_)
      exact T.referenceEtale_rank_above_dimension size u w odd ψ
        (affineDim_le_of_dimAtMost (d:=0) (Or.inl empty)) (by omega)
    · exact codim_subset Set.Subset.rfl (referenceEtale_ordinarySupport k p n 2 T ψ odd ⟨b,size⟩ finite nt u e i dim) (by omega)
  let E := R (2+j) ∪ R 4
  refine ⟨E,complexity_union_add (cx k _ _ T.family ψ odd bounded nt _) (cx k _ _ T.family ψ odd bounded nt _),
    fun u ↦ codimAtLeast_union (cod _ le_rfl u) (cod 4 (by omega) u),?_⟩
  intro z good
  let ι := Algebra.ofId k (Alg k)
  let y := extendVec ι.toRingHom z
  have split : Fin.append (front (n:=2) y) (back (m:=p) y)=y := Fin.append_castAdd_natAdd
  have high (i : ℕ) (hi : j+1 < i) : referenceEtale.rank T.family ψ y i=0 := by
    by_cases far : 4 < i
    · rw [←split]
      exact T.referenceEtale_rank_above_dimension size _ _ odd ψ (geom _) far
    · rcases (show i=2+j ∨ i=4 by omega) with rfl | rfl
      · exact not_ne_iff.mp (fun h ↦ good (Or.inl h))
      · exact not_ne_iff.mp (fun h ↦ good (Or.inr h))
  have bd := (trace k _ n T.family ψ ((le_max_right ..).trans_lt large) odd size.2.2.2.2 bounded nt k ι z).1 _ high
  simpa only [Nat.cast_add,Nat.cast_one] using bd.trans (mul_le_mul_of_nonneg_right
    (show (c:ℝ)≤c+1 by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end DimensionGrowth.Pencil
