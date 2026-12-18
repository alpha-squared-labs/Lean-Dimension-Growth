/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowImage
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}

theorem sweepDense {I : Ideal (Poly k (r+1))} {j : Fin (r+1)}
    (hom : F.IsHomogeneous 4) (irr : Irreducible F)
    (thick : 2 ≤ affineDim (params F P e j ∩ zeroLocus k I)) :
    vanishingIdeal k (sweep F P e I) ≤ Ideal.span {F} := by
  intro G hg
  by_contra miss
  have pr := (projectiveIdeal_of_irreducibleForm hom irr (by decide)).2.1
  have ex : ∃ x, eval x F = 0 ∧ eval x G ≠ 0 := by
    by_contra! all
    apply miss
    rw [← (vanishingIdeal_zeroLocus_eq_radical (K:=k) _).trans pr.radical]
    exact fun z hz ↦ all z (hz F (Ideal.subset_span (by simp)))
  obtain ⟨x,on,v⟩ := ex
  let A := familyCut F G
  choose C eq using fun i : A ↦ i.property.1.1
  let T (i : A) := Submodule.span k {(C i).grid e}
  let S := params F P e j ∩ zeroLocus k I
  have sm : dimAtMost (S \ {0}) (1:ℕ) := by
    apply finiteDimCover (d:=1) (familyCut_count hom irr on v).1 (fun i ↦ (T i : Set _))
    · intro i
      refine Or.inr ⟨1,?_,le_rfl⟩
      rw [subspace_affineDim,finrank_span_singleton ((C i).gridNZ e)]
    rintro u ⟨⟨hp,hi⟩,nu⟩
    obtain ⟨_,z,nz,D,hz,inside,c,nc,rfl⟩ := hp.resolve_left nu
    have van : G ∈ vanishingIdeal k D.pts := by
      refine vanishingIdeal_le_prime_of_open _ D.prime P (fun h ↦ nz (h z hz)) _ ?_ hg
      intro w hw hit
      exact ⟨_,hi,hit,D,D.closed ▸ hw,inside,c,nc,rfl⟩
    let i : A := ⟨D.pts,⟨⟨D,rfl⟩,inside⟩,fun y hy ↦ van y hy⟩
    obtain ⟨b,_,prop⟩ := D.gridProportional (C i) e (eq i).symm
    refine ⟨i,Submodule.mem_span_singleton.mpr ⟨c*b,?_⟩⟩
    rw [prop,smul_smul]
  have origin : dimAtMost ({0} : Set (Vec k (r+1))) (1:ℕ) := by
    rcases dimAtMost_zero_of_finite (Set.finite_singleton (0 : Vec k (r+1))) with z|⟨d,hz,le⟩
    · exact Or.inl z
    exact Or.inr ⟨d,hz,by omega⟩
  have le := affineDim_le_of_dimAtMost (d:=1)
    (dimAtMost_subset (show S ⊆ (S \ {0}) ∪ {0} by
      intro z hz
      exact or_iff_not_imp_right.mpr fun h ↦ ⟨hz,h⟩) (dimAtMost_union sm origin))
  exact (by norm_num : ¬ (2 : WithBot ℕ∞) ≤ ↑(1:ℕ)) (thick.trans le)

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpChowSweep : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {r : ℕ}
    {e : Fin (r+1) ≃ ConicTestGrid} {j : Fin (r+1)} {F P : Poly k 4}
    {I : Ideal (Poly k (r+1))}, F.IsHomogeneous 4 → Irreducible F →
    2 ≤ affineDim (params F P e j ∩ zeroLocus k I) →
    ∃ G : Poly k 4, (∃ x, eval x F = 0 ∧ eval x G ≠ 0) ∧
      ∀ x, eval x F = 0 → eval x G ≠ 0 → x ∈ sweep F P e I

theorem Result.sharpChowSweep : Claim.sharpChowSweep := by
  intro k _ _ _ r e j F P I hom irr thick
  obtain ⟨b,h⟩ := Result.sharpChowIncidence (k:=k) e 4 P.totalDegree
  obtain ⟨a,c⟩ := sweepConstructible I (h F P hom.totalDegree_le le_rfl)
  have pr := (projectiveIdeal_of_irreducibleForm hom irr (by decide)).2.1
  obtain ⟨G,⟨x,⟨_,_,_,C,hx,on,_⟩,nz⟩,g⟩ := openOfDense pr (sweepDense hom irr thick) c
  refine ⟨G,⟨x,on x hx,nz⟩,fun z hz ↦ g z ?_⟩
  rw [zeroLocus_span]
  simpa [aeval_eq_eval]

end DimensionGrowth
