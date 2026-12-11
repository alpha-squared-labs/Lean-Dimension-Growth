/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFibreProjectionCharts

/-! The union of the marked charts misses only a lower-dimensional subset
of the whole closure, even in the presence of extra components of smaller
dimension. The charts on distinct top components are disjoint. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Excision on top components gives a dimension drop on the full closure. -/
theorem topComponentPieces_boundary {K : Type} [Field K] [IsAlgClosed K] {n e : ℕ}
    {S : Set (Vec K n)} (dim : affineDim S = ↑(e+1))
    (U : {C | topComponent S C (e+1)} → Set (Vec K n))
    (small : ∀ t, dimAtMost (t.val \ U t) e) :
    dimAtMost (zeroLocus K (vanishingIdeal K S) \ ⋃ t, U t) e := by
  let I := vanishingIdeal K S
  let M := I.minimalPrimes
  have : Finite M := (I.finite_minimalPrimes_of_isNoetherianRing _).to_subtype
  let := Fintype.ofFinite M
  let enum := (Fintype.equivFin M).symm
  let V (P : M) := zeroLocus K P.val \ ⋃ t, U t
  have part (P : M) : dimAtMost (V P) e := by
    let C := zeroLocus K P.val
    have prime : P.val.IsPrime := P.property.isPrime
    have eq : vanishingIdeal K C = P.val := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
    have upper : affineDim C ≤ ↑(e+1) := by
      rw [← dim]
      change ringKrullDim (_ ⧸ vanishingIdeal K C) ≤ ringKrullDim (_ ⧸ I)
      rw [eq]
      exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective P.property.le)
    by_cases full : affineDim C = ↑(e+1)
    · have top : topComponent S C (e+1) :=
        ⟨by rw [algebraicSet,eq],eq.symm ▸ prime,full,zeroLocus_anti_mono P.property.le⟩
      let t : {C | topComponent S C (e+1)} := ⟨C,top⟩
      exact dimAtMost_subset (S := V P) (T := t.val \ U t) (fun x hx ↦
        ⟨hx.1,fun hu ↦ hx.2 (Set.mem_iUnion.mpr ⟨t,hu⟩)⟩) (small t)
    · apply dimAtMost_subset (Set.sdiff_subset (s := C))
      rcases dimAtMost_of_affineDim_le C upper with empty|⟨v,val,le⟩
      · exact Or.inl empty
      · have ne : v ≠ e+1 := fun same ↦ full (same ▸ val)
        exact Or.inr ⟨v,val,by omega⟩
  have cover : zeroLocus K I \ ⋃ t, U t ⊆ ⋃ j, V (enum j) := by
    rintro x ⟨hx,out⟩
    obtain ⟨P,mem,below⟩ := Ideal.exists_minimalPrimes_le
      (show I ≤ vanishingIdeal K ({x} : Set (Vec K n)) from fun f hf ↦
        (mem_vanishingIdeal_singleton_iff x f).mpr (hx f hf))
    let t : M := ⟨P,mem⟩
    apply Set.mem_iUnion.mpr
    refine ⟨enum.symm t,?_⟩
    rw [enum.apply_symm_apply]
    exact ⟨fun f hf ↦ (mem_vanishingIdeal_singleton_iff x f).mp (below hf),out⟩
  exact dimAtMost_subset cover (dimAtMost_iUnion_fin (fun j ↦ V (enum j)) (fun j ↦ part (enum j)))

/-- The conclusion holds for any simultaneous choice of the finite étale
projections, with the same source charts used for the phase-line sections. -/
theorem fourierPhaseProjectionChart_boundary {k : Type} [Field k] [Fintype k] {n e N : ℕ}
    {S : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} (dim : affineDim S = ↑(e+1))
    (y : {C | topComponent S C (e+1)} → Fin (e+1) → Poly (Alg k) n)
    (t : {C | topComponent S C (e+1)} → Fin (e+1))
    (g : {C | topComponent S C (e+1)} → Poly (Alg k) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C)) :
    let U := fun C : {C | topComponent S C (e+1)} ↦ {x ∈ C.val | eval x (aeval (y C) (g C)) ≠ 0}
    (∀ C, U C ⊆ S) ∧ Pairwise (fun C C' ↦ Disjoint (U C) (U C')) ∧
      dimAtMost (zeroLocus (Alg k) (vanishingIdeal (Alg k) S) \ ⋃ C, U C) e := by
  intro U
  have inside (C) (x) (mem : x ∈ C.val) (nz : eval x (aeval (y C) (g C)) ≠ 0) :
      x ∈ S ∧ ∀ Q ∈ (vanishingIdeal (Alg k) S).minimalPrimes, Q ≠ vanishingIdeal (Alg k) C.val → x ∉ zeroLocus (Alg k) Q := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,on,_,_⟩ := charts C
    exact on x mem nz
  refine ⟨fun C x hx ↦ (inside C x hx.1 hx.2).1,?_,topComponentPieces_boundary dim U ?_⟩
  · intro C C' ne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    apply (inside C x hx.1 hx.2).2 _ (topComponent_minimalPrime dim C'.property) _ _
    · intro eq
      apply ne
      exact Subtype.ext (C.property.1.symm.trans ((congrArg (zeroLocus (Alg k)) eq.symm).trans C'.property.1))
    · exact C'.property.1.symm ▸ hx'.1
  · intro C
    let Z := {x ∈ C.val | eval x (aeval (y C) (g C)) = 0}
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,drop,_⟩ := charts C
    change affineDim Z + 1 ≤ ↑(e+1) at drop
    apply dimAtMost_subset (T := Z)
    · exact fun x hx ↦ ⟨hx.1,of_not_not fun nz ↦ hx.2 ⟨hx.1,nz⟩⟩
    · rcases dimAtMost_of_affineDim_le Z ((affineDim_mono (Set.subset_univ Z)).trans_eq (affineDim_univ _)) with empty|⟨v,val,_⟩
      · exact Or.inl empty
      · rw [val] at drop
        have le : v+1 ≤ e+1 := by exact_mod_cast drop
        exact Or.inr ⟨v,val,by omega⟩

end DimensionGrowth
