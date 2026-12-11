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

/-! Frequency support above a specified cohomological degree, together with
its scalar projection in the original physical coordinates. -/
public noncomputable section
open scoped Classical
open DimensionGrowth.Fourier
namespace DimensionGrowth.MaskedRay

theorem physicalHighSupport_of_fibreDimension (n d L b : ℕ) (positive : 0<L) (top : L≤2*n) :
    ∃ (B p₀ C : ℕ),∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (p : ℕ) (T : Twists k p n n) (ψ : AddChar k ℂ), ψ≠1 → T.size b → T.finiteFibres → (∀ u,dimAtMost (T.domain u) d) →
      ∃ E : Set (Vec (Alg k) (p+n)),complexity E B ∧
        (∀ u : Vec (Alg k) p,codimAtLeast {w | Fin.append u w∈E} (L-d)) ∧
        ∀ z : Vec k (p+n),¬geomGrid E z →
          ‖extensionSum T.family (Algebra.ofId k (Alg k)) ψ z‖ ≤ C*residueSize k^((L-1:ℕ)/2:ℝ) := by
  obtain ⟨complexityBound,cx⟩ := fourier_rankSupport_complexity referenceEtale referenceEtale_fourier b
  obtain ⟨C,q,trace⟩ := extensionSum_of_geometricRank referenceEtale Deligne.referenceEtale_traceAndWeights
    referenceEtale_uniformBetti b
  let m := 2*n+1-L
  refine ⟨complexityBound+m*complexityBound,max 2 q,C,?_⟩
  intro k _ _ large p T ψ nt size finite dims
  have odd := ne_of_gt ((le_max_left ..).trans_lt large)
  let R (j : Fin m) := {z : Vec (Alg k) (p+n) | referenceEtale.rank T.family ψ z (L+j.val)≠0}
  let E := ⋃ j,R j
  have ambient (u : Vec (Alg k) p) : affineDim (T.domain u)≤(n:ℕ) :=
    (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ n)
  have cod (j : Fin m) (u : Vec (Alg k) p) : codimAtLeast {w | Fin.append u w∈R j} (L-d) := by
    rcases dims u with empty | ⟨e,dim,small⟩
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w h ↦ h ?_)
      exact T.referenceEtale_rank_above_dimension size u w odd ψ
        (affineDim_le_of_dimAtMost (d:=0) (Or.inl empty)) (by omega)
    · have le : e≤d := by exact_mod_cast small
      exact codim_subset Set.Subset.rfl
        (referenceEtale_ordinarySupport k p n n T ψ odd ⟨b,size⟩ finite nt u e (L+j.val) dim) (by omega)
  refine ⟨E,(complexity_iUnion_fin R (fun j ↦ cx k _ _ T.family ψ odd size.2.2.2.1 nt _)).enlarge
    (Nat.add_le_add_right (cx k _ _ T.family ψ odd size.2.2.2.1 nt 0).1 _),?_,?_⟩
  · intro u
    rw [show {w | Fin.append u w∈E}=⋃ j,{w | Fin.append u w∈R j} by ext; simp [E]]
    exact topTwist_finiteUnion _ (fun j ↦ cod j u)
  intro z good
  let ι := Algebra.ofId k (Alg k)
  let y := extendVec ι.toRingHom z
  have high (i : ℕ) (hi : L-1 < i) : referenceEtale.rank T.family ψ y i=0 := by
    by_cases far : 2*n < i
    · rw [←show Fin.append (front (n:=n) y) (back (m:=p) y)=y from Fin.append_castAdd_natAdd]
      exact T.referenceEtale_rank_above_dimension size _ _ odd ψ (ambient _) far
    let j : Fin m := ⟨i-L,by dsimp [m];omega⟩
    by_contra nz
    apply good
    exact Set.mem_iUnion.mpr ⟨j,by change referenceEtale.rank T.family ψ y (L+(i-L))≠0; rwa [show L+(i-L)=i by omega]⟩
  exact (trace k _ n T.family ψ ((le_max_right ..).trans_lt large) odd size.2.2.2.2 size.2.2.2.1 nt k ι z).1 (L-1) high

theorem physicalHighSupport (n L b : ℕ) (positive : 0<L) (top : L≤2*n) :
    ∃ (B p₀ C : ℕ),∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (p : ℕ) (T : Twists k p n n) (ψ : AddChar k ℂ), ψ≠1 → T.size b → T.finiteFibres →
      ∃ E : Set (Vec (Alg k) (p+n)),complexity E B ∧
        (∀ u : Vec (Alg k) p,codimAtLeast {w | Fin.append u w∈E} (L-n)) ∧
        ∀ z : Vec k (p+n),¬geomGrid E z →
          ‖extensionSum T.family (Algebra.ofId k (Alg k)) ψ z‖ ≤ C*residueSize k^((L-1:ℕ)/2:ℝ) := by
  obtain ⟨B,p,C,bound⟩ := physicalHighSupport_of_fibreDimension n n L b positive top
  refine ⟨B,p,C,?_⟩
  intro k _ _ char p T ψ nt size finite
  exact bound k char p T ψ nt size finite (fun u ↦ dimAtMost_of_affineDim_le _
    ((affineDim_mono (Set.subset_univ (T.domain u))).trans_eq (affineDim_univ n)))

open DimensionGrowth.Pencil

@[expose] def physicalScalarFibre {K : Type} [Field K] {n : ℕ} (E : Set (Vec K ((2+n)+n)))
    (z : Vec K (n+n)) : Set (Vec K 2) := {a | Fin.append (Fin.append a (front z)) (back z)∈E}

theorem physicalScalarFibre_support {K : Type} [Field K] [IsAlgClosed K] {n j b : ℕ} (small : j≤n)
    (E : Set (Vec K ((2+n)+n))) (size : complexity E b)
    (fibres : ∀ u,codimAtLeast {w | Fin.append u w∈E} j) :
    complexity (joint (physicalScalarFibre E)) ((n+n)+2+b) ∧ ∀ a,codimAtLeast {z | a∈physicalScalarFibre E z} j := by
  let regroup := assocBlocks (K:=K) 2 n n
  let reorder := regroup.comp (joinBlocks (rightBlock (n+n) 2) (leftBlock (n+n) 2))
  have read (u : Vec K (2+(n+n))) : regroup u=
      Fin.append (Fin.append (front u) (front (n:=n) (back u))) (back (m:=n) (back u)) := rfl
  constructor
  · have eq : joint (physicalScalarFibre E)=reorder ⁻¹' E := by
      ext y
      change _ ↔ regroup (Fin.append (back (m:=n+n) y) (front (n:=2) y))∈E
      simp only [read,left_append,right_append]
      rfl
    exact eq ▸ complexity_linearPullback reorder size
  intro a
  let Y := {z : Vec K (n+n) | regroup (Fin.append a z)∈E}
  have cy : complexity Y ((2+(n+n))+b) := (complexity_linearPullback regroup size).fibre a
  have d := incidence_dimension_over_head (m:=n) (n:=n) (a:=n) (d:=n-j) Y cy Set.univ
    (dimAtMost_of_affineDim_le _ (affineDim_univ n).le) (fun _ _ ↦ Set.mem_univ _) (fun h ↦ by
      change dimAtMost {w | regroup (Fin.append a (Fin.append h w))∈E} _
      simp only [read,left_append,right_append]
      rcases fibres (Fin.append a h) with empty | ⟨_,dim⟩
      · exact Or.inl empty
      · exact dimAtMost_of_affineDim_le _ dim)
  have eq : {z | a∈physicalScalarFibre E z}=Y := by ext z; simp only [Y,read,left_append,right_append];rfl
  refine Or.inr ⟨by omega,?_⟩
  rw [eq,show n+n-j=n+(n-j) by omega]
  exact affineDim_le_of_dimAtMost d

theorem physicalScalarFibre_grid {k : Type} [Field k] {n : ℕ} (E : Set (Vec (Alg k) ((2+n)+n)))
    (z : Vec k (n+n)) (s : Vec k 2) :
    geomGrid (physicalScalarFibre E (extendVec (algebraMap k (Alg k)) z)) s ↔
      geomGrid E (Fin.append (Fin.append s (front z)) (back z)) := by
  let η := algebraMap k (Alg k)
  have pack {p n} (u : Vec k p) (v : Vec k n) :
      extendVec η (Fin.append u v)=Fin.append (extendVec η u) (extendVec η v) := by
    funext i
    cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  change _ ↔ extendVec η (Fin.append _ _)∈E
  simp only [pack]
  rfl

end DimensionGrowth.MaskedRay
