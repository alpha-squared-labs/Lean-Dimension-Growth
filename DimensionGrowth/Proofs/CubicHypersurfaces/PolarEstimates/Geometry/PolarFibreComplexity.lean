/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarReductionTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicGoodReductions
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Uniform complexity of the actual displacement loci across all
residue fields. A zero pattern of the universal coefficient tests fixes
the dimension of the polar singular fibre at that displacement. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem fibreDimensionPredicate_complexity {R : Type} [CommRing R] {m n s : ℕ}
    (u : Poly (Poly R m) n) (G : Fin s → Poly (Poly R m) n) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : R →+* k) (P : WithBot ℕ∞ → Prop),
      complexity {h | P (affineDim (chartFibreAt φ h u G))} b := by
  obtain ⟨H,tests⟩ := chartAffineDim_reductionTests u G
  let q := Fintype.card ↥H
  let e := Fintype.equivFin ↥H
  let f (i : Fin q) : Poly R m := (e.symm i).val
  let D := Finset.univ.sup fun i ↦ (f i).totalDegree
  let masks := Finset (Fin q)
  let idx := Fintype.equivFin masks
  let b := m+(2*q+D)+1
  refine ⟨m+Fintype.card masks*b,?_⟩
  intro k _ _ φ P
  let g (i : Fin q) := map φ (f i)
  let U (A : masks) : Chart k m :=
    ⟨List.ofFn (fun i ↦ if i∈A then g i else 0),List.ofFn (fun i ↦ if i∈A then 1 else g i)⟩
  have eq (A : masks) (x : Vec k m) : x∈(U A).carrier ↔ ∀ i, eval₂ φ x (f i)=0 ↔ i∈A := by
    simp only [U,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_ofFn_iff]
    constructor
    · rintro ⟨v,w⟩ i
      by_cases h : i∈A
      · simpa [h] using (show eval₂ φ x (f i)=0 by simpa [g,h,eval_map] using v i)
      · simpa [h] using (show eval₂ φ x (f i)≠0 by simpa [g,h,eval_map] using w i)
    · intro h
      constructor <;> intro i <;> by_cases hi : i∈A <;> simp [hi,g,eval_map,h i]
  have small (A : masks) : complexity (U A).carrier b := by
    apply Chart.complexity_carrier
    constructor
    · simp [U,two_mul]
    · intro p hp
      have cap (i : Fin q) : (g i).totalDegree ≤ D :=
        (show (g i).totalDegree ≤ (f i).totalDegree from Finset.sup_mono (support_map_subset φ (f i))).trans
          (Finset.le_sup (f:=fun j ↦ (f j).totalDegree) (Finset.mem_univ i))
      rcases List.mem_append.mp hp with h | h
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        by_cases hi : i∈A <;> simp only [hi,ite_true,ite_false,totalDegree_zero]
        · exact (cap i).trans (Nat.le_add_left ..)
        · exact Nat.zero_le _
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        by_cases hi : i∈A <;> simp only [hi,ite_true,ite_false,totalDegree_one]
        · exact Nat.zero_le _
        · exact (cap i).trans (Nat.le_add_left ..)
  let target := {x | P (affineDim (chartFibreAt φ x u G))}
  let pieces (i : Fin (Fintype.card masks)) :=
    if ((U (idx.symm i)).carrier ∩ target).Nonempty then (U (idx.symm i)).carrier else ∅
  have present : target=⋃ i,pieces i := by
    ext x
    constructor
    · intro hx
      let A : masks := Finset.univ.filter (fun i ↦ eval₂ φ x (f i)=0)
      have ax := (eq A x).mpr (fun i ↦ ⟨fun hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
        fun hi ↦ (Finset.mem_filter.mp hi).2⟩)
      refine Set.mem_iUnion.mpr ⟨idx A,?_⟩
      simpa [pieces,idx.symm_apply_apply,show ((U A).carrier ∩ target).Nonempty from ⟨x,ax,hx⟩] using ax
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      simp only [pieces] at hi
      split at hi
      · rename_i hit
        obtain ⟨y,hy,py⟩ := hit
        have same := tests k k (eval₂Hom φ x) (eval₂Hom φ y) (fun a ha ↦ by
          change eval₂ φ x a=0 ↔ eval₂ φ y a=0
          simpa only [f,Equiv.symm_apply_apply] using
            ((eq _ x).mp hi (e ⟨a,ha⟩)).trans (((eq _ y).mp hy (e ⟨a,ha⟩)).symm))
        change affineDim (chartFibreAt φ x u G)=affineDim (chartFibreAt φ y u G) at same
        exact (congrArg P same).mpr py
      · exact hi.elim
  change complexity target _
  rw [present]
  apply complexity_iUnion_fin
  intro i
  dsimp only [pieces]
  split
  · exact small _
  · exact ⟨by dsimp [b];omega,[],by simp,by simp,by simp⟩

/-- The complexity is chosen from the ambient dimension alone, before
the field, cubic and fibre dimension predicate. -/
theorem polarFibreDimension_complexity (n : ℕ) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k n), F.totalDegree≤3 →
      ∀ P : WithBot ℕ∞ → Prop, complexity {h | P (affineDim (polarInfinity F h))} b := by
  let U : Poly (Poly ℤ (FlagParameters n)) n := flagCubicModel X
  obtain ⟨s,G,realize⟩ := polarInfinity_equations U
  obtain ⟨b,cover⟩ := fibreDimensionPredicate_complexity 1 G
  refine ⟨b,?_⟩
  intro k _ _ F deg P
  let t (i : Fin (FlagParameters n)) := F.coeff ((Fintype.equivFin (flagCubicExponents n)).symm i).val
  let φ := (aeval t : _ →ₐ[ℤ] k).toRingHom
  have model : map φ U=F := smoothCubic_originalFamily F deg
  simpa only [realize,model] using cover k φ P

end DimensionGrowth
