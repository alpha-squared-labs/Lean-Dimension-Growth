/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarWeights

/-! Adapt the columns of a geometric flag one hyperplane at a time.
Each step keeps the original indices of all surviving weights. -/

public noncomputable section
open Module Submodule
namespace DimensionGrowth

/-- Eliminate one coordinate using a column of maximal weight amongst
those seen by the new linear form. Subtracting the pivot then preserves
the lower support bound for every surviving column. Their span is the
entire hyperplane section of the preceding span. -/
theorem weightedHyperplanePivot {k : Type} [Field k] {n r : ℕ} (w : Vec ℝ n)
    (u : Vec ℝ (r+1)) (x : Fin (r+1) → Vec k n) (f : Vec k n →ₗ[k] k)
    (support : ∀ i, supportedAtWeight w (u i) (x i)) (seen : ∃ i, f (x i) ≠ 0) :
    ∃ (p : Fin (r+1)) (y : Fin r → Vec k n), f (x p) ≠ 0 ∧
      (∀ j, supportedAtWeight w (u (p.succAbove j)) (y j)) ∧
      span k (Set.range y) = span k (Set.range x) ⊓ LinearMap.ker f := by
  classical
  let I := Finset.univ.filter (fun i ↦ f (x i) ≠ 0)
  have existsI : I.Nonempty := by
    obtain ⟨i,hi⟩ := seen
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨p,hp,maximal⟩ := I.exists_max_image u existsI
  have nonzero : f (x p) ≠ 0 := (Finset.mem_filter.mp hp).2
  let U := span k (Set.range x)
  let T := (LinearMap.id : Vec k n →ₗ[k] Vec k n) - f.smulRight ((f (x p))⁻¹ • x p)
  let y (j : Fin r) := T (x (p.succAbove j))
  have proj (v : Vec k n) : T v = v-(f v / f (x p)) • x p := by
    simp [T,smul_smul,div_eq_mul_inv]
  have image (v : Vec k n) : f (T v) = 0 := by
    rw [proj,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nonzero,sub_self]
  have fix (v : Vec k n) (ker : f v = 0) : T v = v := by simp [proj,ker]
  have xp : x p ∈ U := subset_span (Set.mem_range_self p)
  have memU (v : Vec k n) (mem : v ∈ U) : T v ∈ U := by
    rw [proj]; exact U.sub_mem mem (U.smul_mem _ xp)
  have mapU : U.map T = U ⊓ LinearMap.ker f := by
    ext v
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨memU z hz,image z⟩
    · rintro ⟨hv,ker⟩
      exact ⟨v,hv,fix v ker⟩
  refine ⟨p,y,nonzero,?_,?_⟩
  · intro j i nz
    let t := p.succAbove j
    by_cases hit : x t i ≠ 0
    · exact support t i hit
    have raw : (T (x t)) i ≠ 0 := nz
    rw [proj] at raw
    have active : f (x t) ≠ 0 := by
      intro z
      exact raw (by simp [z,not_ne_iff.mp hit])
    have pivot : x p i ≠ 0 := by
      intro z
      exact raw (by simp [Pi.sub_apply,Pi.smul_apply,z,not_ne_iff.mp hit])
    exact (maximal t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩)).trans (support p i pivot)
  · change span k (Set.range y) = U ⊓ LinearMap.ker f
    rw [← mapU]
    change span k (Set.range y) = (span k (Set.range x)).map T
    rw [Submodule.map_span]
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact subset_span ⟨_,Set.mem_range_self _,rfl⟩
    · apply span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      by_cases e : i = p
      · subst i
        simp [proj,nonzero]
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr e
        exact subset_span (Set.mem_range_self j)

/-- The separating functional exists for any codimension-one inclusion,
including flags over the algebraic closure. The pivot and the new columns
come from the incoming span and retain its original weights. -/
theorem weightedSubspacePivot {k : Type} [Field k] {n r : ℕ} (w : Vec ℝ n)
    (u : Vec ℝ (r+1)) (x : Fin (r+1) → Vec k n) (D U : Submodule k (Vec k n))
    (support : ∀ i, supportedAtWeight w (u i) (x i)) (generate : span k (Set.range x) = U)
    (sub : D ≤ U) (dim : finrank k D+1 = finrank k U) :
    ∃ (p : Fin (r+1)) (y : Fin r → Vec k n), x p ∈ U ∧ x p ∉ D ∧
      (∀ j, supportedAtWeight w (u (p.succAbove j)) (y j)) ∧ span k (Set.range y) = D := by
  classical
  obtain ⟨j,out⟩ : ∃ j, x j ∉ D := by
    by_contra! all
    have contained : U ≤ D := generate ▸ span_le.mpr (fun _ ⟨i,e⟩ ↦ e ▸ all i)
    have := Submodule.finrank_mono contained
    omega
  obtain ⟨f,test,van⟩ := D.exists_le_ker_of_notMem out
  obtain ⟨p,y,hp,hg,hs⟩ := weightedHyperplanePivot w u x f support ⟨j,test⟩
  have any (i) : x i ∈ U := generate ▸ subset_span (Set.mem_range_self i)
  have proper : U ⊓ LinearMap.ker f < U := lt_of_le_of_ne inf_le_left (by
    intro e
    have bad : x p ∈ U ⊓ LinearMap.ker f := by rw [e]; exact any p
    exact hp bad.2)
  have upper := Submodule.finrank_lt_finrank_of_lt proper
  have eq := Submodule.eq_of_le_of_finrank_le (le_inf sub van) (by omega)
  rw [generate] at hs
  exact ⟨p,y,any p,fun h ↦ hp (van h),hg,hs.trans eq.symm⟩

end DimensionGrowth
