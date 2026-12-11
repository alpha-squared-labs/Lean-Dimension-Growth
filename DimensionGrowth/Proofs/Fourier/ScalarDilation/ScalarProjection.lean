/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
public import DimensionGrowth.Statements.Analytic

/-! Projection from the two scalar variables in the nine-variable fourth-moment argument. At fixed
scalar-fibre dimension t, at most 2-t conditions are lost on the base. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private theorem joint_append_mem {k : Type} {n m : ℕ} (S : Vec k n → Set (Vec k m))
    (z : Vec k n) (x : Vec k m) : Fin.append z x ∈ joint S ↔ x ∈ S z := by simp [joint]

/-- In a plane of scalar parameters the dimension-t stratum in the
original variables has codimension at least j-(2-t). -/
theorem scalarProjection_codim {k : Type} [Field k] [IsAlgClosed k] {n b t j : ℕ}
    (S : Vec k n → Set (Vec k 2)) (hb : complexity (joint S) b) (ht : t ≤ 2)
    (slices : ∀ a, codimAtLeast {z | a ∈ S z} j) :
    codimAtLeast {z | (S z).Nonempty ∧ affineDim (S z) = t} (j-(2-t)) := by
  let Z := {z | (S z).Nonempty ∧ affineDim (S z) = t}
  by_cases hj : j ≤ n
  · refine Or.inr ⟨by omega,?_⟩
    by_cases small : j ≤ 2-t
    · rw [Nat.sub_eq_zero_of_le small,Nat.sub_zero]
      exact (affineDim_mono (Set.subset_univ Z)).trans_eq (affineDim_univ n)
    let d := n-(j-(2-t))
    have budget : 2+(n-j) = d+t := by dsimp [d]; omega
    have relative (a : Vec k 2) : dimAtMost {z | Fin.append z a ∈ joint S} ((n-j : ℕ) : ℤ) := by
      simp only [joint_append_mem]
      rcases slices a with empty | ⟨_,dim⟩
      · exact Or.inl empty
      · exact dimAtMost_of_affineDim_le _ dim
    have total := incidence_dimension_over_tail (joint S) ⟨_,hb⟩ Set.univ
      (Or.inr ⟨2,affineDim_univ 2,le_rfl⟩ : dimAtMost (Set.univ : Set (Vec k 2)) (2 : ℕ))
      (fun _ _ ↦ Set.mem_univ _) relative
    rw [budget] at total
    cases t with
    | zero =>
      have base := coordinateImage_dimAtMost (n := n+2) (by simpa only [Nat.add_zero] using total)
        (Fin.castAdd 2 (n := n))
      apply affineDim_le_of_dimAtMost (dimAtMost_subset (T := (fun y : Vec k (n+2) ↦ y ∘ Fin.castAdd 2) '' joint S) ?_ base)
      intro z hz
      obtain ⟨x,hx⟩ := hz.1
      exact ⟨Fin.append z x,(joint_append_mem S z x).mpr hx,funext (Fin.append_left z x)⟩
    | succ s =>
      obtain ⟨_,cover⟩ := largeFibreCover n 2 b d s
      obtain ⟨Y,_,dy,incl⟩ := cover k (joint S) hb total
      apply affineDim_le_of_dimAtMost (dimAtMost_subset (T := Y) ?_ dy)
      intro z hz
      apply incl
      change ¬dimAtMost {x | Fin.append z x ∈ joint S} s
      simp only [joint_append_mem]
      intro low
      have dim := affineDim_le_of_dimAtMost low
      change affineDim (S z) ≤ (s : WithBot ℕ∞) at dim
      rw [hz.2] at dim
      exact (Nat.not_succ_le_self s) (by exact_mod_cast dim)
  · apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨a,ha⟩ := hz.1
    rcases slices a with empty | ⟨le,_⟩
    · exact Set.notMem_empty z (empty ▸ (show z ∈ {z | a ∈ S z} from ha))
    · exact hj le

/-- The bounded geometric grid theorem counts the original rational
points, including when the equations of the stratum are only geometric. -/
theorem finiteFieldConstructible_count (b m : ℕ) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] (S : Set (Vec (Alg k) m)) (t : ℕ),
      complexity S b → dimAtMost S t →
      CardBound {x : Vec k m | geomGrid S x} (C * residueSize k ^ t) := by
  classical
  obtain ⟨C,grid⟩ := constructibleGrid_bound b m
  refine ⟨C, fun k _ _ S t hb ht ↦ ?_⟩
  let ι : k ↪ Alg k := ⟨_,(algebraMap k (Alg k)).injective⟩
  let G : Fin m → Finset (Alg k) := fun _ ↦ Finset.univ.map ι
  let f := extendVec (n := m) (algebraMap k (Alg k))
  have inj : Function.Injective f := fun _ _ eq ↦ funext fun i ↦ ι.injective (congrFun eq i)
  have maps : Set.MapsTo f {x : Vec k m | geomGrid S x} (S ∩ gridSet G) := by
    intro x hx
    exact ⟨hx, fun i ↦ Finset.mem_map.mpr ⟨x i,Finset.mem_univ _,rfl⟩⟩
  have h := grid (Alg k) S G t (Fintype.card k) Fintype.card_pos hb ht (fun _ ↦ by simp [G])
  exact ⟨Set.toFinite _, ((Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard_of_injOn f maps inj.injOn h.1)).trans h.2⟩

/-- Projecting a stratum back to the original variables costs 2-t in
codimension and at most C q^t scalar points, uniformly in the finite field. -/
theorem projectScalarStrata : Claim.projectScalarStrata := by
  intro n b
  choose d strata using fun i : Fin 3 ↦ fibreDimensionStratum_complexity n 2 b i.val
  obtain ⟨C,count⟩ := finiteFieldConstructible_count b 2
  refine ⟨C,Finset.univ.sup d,?_⟩
  intro k _ _ S t j hb ht slices
  let i : Fin 3 := ⟨t,by omega⟩
  have fibre (z) : {x | Fin.append z x ∈ joint S} = S z := Set.ext (fun x ↦ joint_append_mem S z x)
  refine ⟨?_,scalarProjection_codim S hb ht slices,?_⟩
  · simpa only [fibre,i] using (strata i (Alg k) (joint S) hb).enlarge (Finset.le_sup (Finset.mem_univ i))
  · intro z hz
    exact count k (S z) t (fibre z ▸ complexity.fibre hb z) (Or.inr ⟨t,hz.2,le_rfl⟩)

end DimensionGrowth
