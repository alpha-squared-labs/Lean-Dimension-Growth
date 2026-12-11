/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Distinct geometric strata can produce the same numerical row; their
supports are united before applying the original Poisson row interface. -/

public noncomputable section
namespace DimensionGrowth

/-- A fixed table of the weights on a finite index set, independent of
the field and of the supports realizing the rows. -/
@[expose] def finiteSupportTable {ι : Type} [Fintype ι] (row : ι → ℝ × ℕ) : List (ℝ × ℕ) :=
  List.ofFn (row ∘ (Fintype.equivFin ι).symm)

theorem finiteSupportTable_mem {ι : Type} [Fintype ι] (row : ι → ℝ × ℕ) (a : ℝ × ℕ) :
    a∈finiteSupportTable row ↔ ∃ i, row i=a := by
  rw [finiteSupportTable,List.mem_ofFn]
  exact ⟨fun ⟨j,h⟩ ↦ ⟨_,h⟩,fun ⟨i,h⟩ ↦ ⟨Fintype.equivFin ι i,by simpa using h⟩⟩

/-- Unite the supports of identical numerical weights before forming the
row estimate. The exponent test can then be applied at any fixed scale. -/
theorem rows_of_finiteSupports {k : Type} [Field k] [Fintype k] {n b : ℕ} {ι : Type} [Fintype ι]
    (row : ι → ℝ × ℕ) (S : ι → Set (Vec (Alg k) (n+n))) (G : Vec k (n+n) → ℂ) (C : ℝ)
    (cap : ∀ i,(row i).2 ≤ n+n)
    (complex : ∀ i,complexity (S i) b) (dims : ∀ i,codimAtLeast (S i) (row i).2)
    (cover : ∀ z,∃ i,geomGrid (S i) z ∧ ‖G z‖ ≤ C*residueSize k^(row i).1) :
    rows G (finiteSupportTable row) ((n+n)+Fintype.card ι*((n+n)+b)+Fintype.card ι) C := by
  classical
  let t := Fintype.card ι
  let order := (Fintype.equivFin ι).symm
  let V (a : ℝ × ℕ) (j : Fin t) := if row (order j)=a then S (order j) else ∅
  let U (a : ℝ × ℕ) := ⋃ j,V a j
  let table := finiteSupportTable row
  have mem (a) : a∈table ↔ ∃ j : Fin t,row (order j)=a := List.mem_ofFn
  refine ⟨U,?_,?_⟩
  · intro a ha
    have vc (j) : complexity (V a j) ((n+n)+b) := by
      by_cases same : row (order j)=a
      · simpa [V,same] using (complex (order j)).enlarge (by omega : b ≤ (n+n)+b)
      · simp only [V,same,ite_false]
        exact ⟨by omega,[],by simp,by simp,by simp⟩
    have vd (j) : dimAtMost (V a j) ((n+n)-a.2:ℕ) := by
      by_cases same : row (order j)=a
      · simp only [V,same,ite_true]
        rcases same ▸ dims (order j) with empty | ⟨_,d⟩
        · exact Or.inl empty
        · exact dimAtMost_of_affineDim_le _ d
      · exact Or.inl (by simp [V,same])
    obtain ⟨j,eq⟩ := (mem a).mp ha
    exact ⟨(complexity_iUnion_fin (V a) vc).enlarge (Nat.le_add_right ..),
      Or.inr ⟨eq ▸ cap _,affineDim_le_of_dimAtMost (dimAtMost_iUnion_fin (V a) vd)⟩⟩
  · intro z
    obtain ⟨i,s,bd⟩ := cover z
    obtain ⟨j,rfl⟩ := order.surjective i
    exact ⟨_,(mem _).mpr ⟨j,rfl⟩,Set.mem_iUnion.mpr ⟨j,by simpa [V,geomGrid] using s⟩,bd⟩

theorem fitsFifth_of_finiteSupports {k : Type} [Field k] [Fintype k] {n b : ℕ} {ι : Type} [Fintype ι]
    (row : ι → ℝ × ℕ) (S : ι → Set (Vec (Alg k) (n+n))) (G : Vec k (n+n) → ℂ) (C : ℝ)
    (budget : ∀ i,6*(row i).1-(row i).2 ≤ 5*(n:ℝ)-16) (cap : ∀ i,(row i).2 ≤ n+n)
    (complex : ∀ i,complexity (S i) b) (dims : ∀ i,codimAtLeast (S i) (row i).2)
    (cover : ∀ z,∃ i,geomGrid (S i) z ∧ ‖G z‖ ≤ C*residueSize k^(row i).1) :
    fitsFifth G C ((n+n)+Fintype.card ι*((n+n)+b)+Fintype.card ι) := by
  refine ⟨finiteSupportTable row,by simp [finiteSupportTable],?_,rows_of_finiteSupports row S G C cap complex dims cover⟩
  intro a ha
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem row a).mp ha
  exact budget i

end DimensionGrowth
