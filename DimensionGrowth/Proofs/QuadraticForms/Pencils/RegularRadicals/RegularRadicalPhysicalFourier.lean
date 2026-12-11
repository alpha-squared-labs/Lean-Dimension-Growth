/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencySupports
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistFourierBound
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencyCoordinates

/-! Ordinary Fourier support in the nine original physical frequencies
of the rank-six, one-radical case of the count for pencils regular modulo the common radical. -/
public noncomputable section
open scoped Classical
open DimensionGrowth.Fourier
namespace DimensionGrowth.RegularRadical

/-- The joint exceptional support for the nine original outputs has
codimension at least one on every geometric base fibre. Off that support
the degree-one unnormalized trace is bounded by a constant times q^(9/2). -/
theorem nineFrequencySupport (b : ℕ) :
    ∃ (B p₀ C : ℕ),∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (p : ℕ) (T : Twists k p 9 9) (ψ : AddChar k ℂ), ψ≠1 → T.size b → T.finiteFibres →
      ∃ E : Set (Vec (Alg k) (p+9)),complexity E B ∧
        (∀ u : Vec (Alg k) p,codimAtLeast {w | Fin.append u w∈E} 1) ∧
        ∀ z : Vec k (p+9),¬geomGrid E z →
          ‖extensionSum T.family (Algebra.ofId k (Alg k)) ψ z‖ ≤ C*residueSize k^((9:ℝ)/2) := by
  obtain ⟨d,cx⟩ := fourier_rankSupport_complexity referenceEtale referenceEtale_fourier b
  obtain ⟨C,q,trace⟩ := extensionSum_of_geometricRank referenceEtale Deligne.referenceEtale_traceAndWeights
    referenceEtale_uniformBetti b
  refine ⟨d+9*d,max 2 q,C,?_⟩
  intro k _ _ large p T ψ nt size finite
  have odd := ne_of_gt ((le_max_left ..).trans_lt large)
  let R (j : Fin 9) := {z : Vec (Alg k) (p+9) | referenceEtale.rank T.family ψ z (10+j.val)≠0}
  let E := ⋃ j,R j
  have geom (u : Vec (Alg k) p) : affineDim (T.domain u)≤(9:ℕ) :=
    (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 9)
  have cod (j : Fin 9) (u : Vec (Alg k) p) : codimAtLeast {w | Fin.append u w∈R j} 1 := by
    rcases dimAtMost_of_affineDim_le _ (geom u) with empty | ⟨e,dim,small⟩
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w h ↦ h ?_)
      exact T.referenceEtale_rank_above_dimension size u w odd ψ
        (affineDim_le_of_dimAtMost (d:=0) (Or.inl empty)) (by omega)
    · have le : e≤9 := by exact_mod_cast small
      exact codim_subset Set.Subset.rfl
        (referenceEtale_ordinarySupport k p 9 9 T ψ odd ⟨b,size⟩ finite nt u e (10+j.val) dim) (by omega)
  refine ⟨E,(complexity_iUnion_fin R (fun j ↦ cx k _ _ T.family ψ odd size.2.2.2.1 nt _)).enlarge
    (Nat.add_le_add_right (cx k _ _ T.family ψ odd size.2.2.2.1 nt 0).1 _),?_,?_⟩
  · intro u
    rw [show {w | Fin.append u w∈E}=⋃ j,{w | Fin.append u w∈R j} by ext; simp [E]]
    exact topTwist_finiteUnion _ (fun j ↦ cod j u)
  intro z good
  let ι := Algebra.ofId k (Alg k)
  let y := extendVec ι.toRingHom z
  have high (i : ℕ) (hi : 9 < i) : referenceEtale.rank T.family ψ y i=0 := by
    by_cases far : 18 < i
    · rw [←show Fin.append (front (n:=9) y) (back (m:=p) y)=y from Fin.append_castAdd_natAdd]
      exact T.referenceEtale_rank_above_dimension size _ _ odd ψ (geom _) far
    let j : Fin 9 := ⟨i-10,by omega⟩
    by_contra nz
    apply good
    exact Set.mem_iUnion.mpr ⟨j,by change referenceEtale.rank T.family ψ y (10+(i-10))≠0; rwa [show 10+(i-10)=i by omega]⟩
  exact (trace k _ 9 T.family ψ ((le_max_right ..).trans_lt large) odd size.2.2.2.2 size.2.2.2.1 nt k ι z).1 9 high

open DimensionGrowth.Pencil
/-- Switch the geometric scalar pair to the last block for scalar projection. -/
@[expose] def physicalScalarFibre {K : Type} [Field K] (E : Set (Vec K ((2+9)+9)))
    (z : Vec K (9+9)) : Set (Vec K 2) := {a | Fin.append (Fin.append a (front z)) (back z)∈E}

theorem physicalScalarFibre_support {K : Type} [Field K] [IsAlgClosed K] {b : ℕ}
    (E : Set (Vec K ((2+9)+9))) (size : complexity E b)
    (fibres : ∀ u,codimAtLeast {w | Fin.append u w∈E} 1) :
    complexity (joint (physicalScalarFibre E)) (20+b) ∧ ∀ a,codimAtLeast {z | a∈physicalScalarFibre E z} 1 := by
  let regroup := assocBlocks (K:=K) 2 9 9
  let reorder := regroup.comp (joinBlocks (rightBlock 18 2) (leftBlock 18 2))
  have read (u : Vec K (2+(9+9))) : regroup u=
      Fin.append (Fin.append (front u) (front (n:=9) (back u))) (back (m:=9) (back u)) := rfl
  constructor
  · have eq : joint (physicalScalarFibre E)=reorder ⁻¹' E := by
      ext y
      change _ ↔ regroup (Fin.append (back (m:=18) y) (front (n:=2) y))∈E
      simp only [read,left_append,right_append]
      rfl
    exact eq ▸ complexity_linearPullback reorder size
  intro a
  let Y := {z : Vec K (9+9) | regroup (Fin.append a z)∈E}
  have cy : complexity Y (20+b) := (complexity_linearPullback regroup size).fibre a
  have d := incidence_dimension_over_head (m:=9) (n:=9) (a:=9) (d:=8) Y cy Set.univ
    (dimAtMost_of_affineDim_le _ (affineDim_univ 9).le) (fun _ _ ↦ Set.mem_univ _) (fun h ↦ by
      change dimAtMost {w | regroup (Fin.append a (Fin.append h w))∈E} _
      simp only [read,left_append,right_append]
      rcases fibres (Fin.append a h) with empty | ⟨_,dim⟩
      · exact Or.inl empty
      · exact dimAtMost_of_affineDim_le _ dim)
  have eq : {z | a∈physicalScalarFibre E z}=Y := by ext z; simp only [Y,read,left_append,right_append];rfl
  exact Or.inr ⟨by decide,eq ▸ affineDim_le_of_dimAtMost d⟩

end DimensionGrowth.RegularRadical
