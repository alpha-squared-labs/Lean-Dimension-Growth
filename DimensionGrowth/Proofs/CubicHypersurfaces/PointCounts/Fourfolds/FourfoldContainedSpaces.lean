/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSpaceIncidence
import Mathlib.RingTheory.Nullstellensatz

/-! A uniform bound for all geometric three-spaces contained in the
cubic, including when it has a point vertex. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem ncard_union_cover {α : Type*} {S A B : Set α} {a b : ℕ}
    (sub : S ⊆ A ∪ B) (ha : A.Finite ∧ A.ncard ≤ a) (hb : B.Finite ∧ B.ncard ≤ b) :
    S.Finite ∧ S.ncard ≤ a+b := by
  have fin := ha.1.union hb.1
  exact ⟨fin.subset sub, ((Set.ncard_le_ncard sub fin).trans (Set.ncard_union_le A B)).trans
    (Nat.add_le_add ha.2 hb.2)⟩

variable {k : Type} [Field k]

private theorem count_of_transverse_bound [Infinite k] {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (rank : 5 ≤ effective F) (S : Set (Submodule k (Vec k 6)))
    (sub : S ⊆ fourfoldThreeSpaces F) (b : ℕ)
    (transverse : ∀ U ∈ S, let T := {V ∈ fourfoldThreeSpaces F | U ⊔ V = ⊤}
      T.Finite ∧ T.ncard ≤ b) :
    S.Finite ∧ S.ncard ≤ (b+b)+(3+6) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨U, hu⟩
  · simp
  let cross (A : Submodule k (Vec k 6)) := {V ∈ fourfoldThreeSpaces F | A ⊔ V = ⊤}
  by_cases pair : ∃ V ∈ S, U ≠ V ∧ U ⊔ V ≠ ⊤
  · obtain ⟨V, hv, ne, proper⟩ := pair
    let H := U ⊔ V
    let W := U ⊓ V
    have dim := Submodule.finrank_sup_add_finrank_inf_eq U V
    have ambient := H.finrank_le.trans_eq (finrank_fin_fun (R := k))
    have line : 2 ≤ finrank k W := by
      rw [(sub hu).1, (sub hv).1] at dim
      change finrank k H + finrank k W = 4+4 at dim
      omega
    let inside := {A ∈ fourfoldThreeSpaces F | A ≤ H}
    let through := {A ∈ fourfoldThreeSpaces F | W ≤ A}
    have cover : S ⊆ (cross U ∪ cross V) ∪ (inside ∪ through) := by
      intro A ha
      by_cases ua : U ⊔ A = ⊤
      · exact Or.inl (Or.inl ⟨sub ha, ua⟩)
      by_cases va : V ⊔ A = ⊤
      · exact Or.inl (Or.inr ⟨sub ha, va⟩)
      exact Or.inr ((adjacentThreeSpaces_alternative U V A (sub hu).1 (sub hv).1 (sub ha).1 ne proper ua va).imp
        (fun h ↦ ⟨sub ha, h⟩) (fun h ↦ ⟨sub ha, h⟩))
    exact ncard_union_cover cover (ncard_union_cover Set.Subset.rfl (transverse U hu) (transverse V hv))
      (ncard_union_cover Set.Subset.rfl (fourfoldThreeSpaces_in_hyperplane hom irr H proper)
        (fourfoldThreeSpaces_containing hom irr rank W line))
  · have cover : S ⊆ cross U ∪ {U} := by
      intro V hv
      by_cases eq : U = V
      · exact Or.inr eq.symm
      exact Or.inl ⟨sub hv, not_not.mp (fun h ↦ pair ⟨V, hv, eq, h⟩)⟩
    have h := ncard_union_cover cover (transverse U hu)
      (show ({U} : Set _).Finite ∧ ({U} : Set _).ncard ≤ 1 by simp)
    exact ⟨h.1, h.2.trans (by omega)⟩

/-- On a geometrically integral cubic fourfold with projective singular
locus of dimension at most two and at least five effective variables,
the total number of contained geometric three-spaces is at most 3465. -/
theorem cubicFourfold_containedThreeSpaces [IsAlgClosed k] {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (rank : 5 ≤ effective F) (sing : dimAtMost (singularCone F) 3) :
    (fourfoldThreeSpaces F).Finite ∧ (fourfoldThreeSpaces F).ncard ≤ 3465 := by
  classical
  obtain ⟨l, total, good, cover⟩ := cubicFourfold_singularDegreeCover hom irr sing
  let S := fourfoldThreeSpaces F
  let piece (i : Fin l.length) := l.get i
  let exceptional (i : Fin l.length) := {U ∈ S | (piece i).2.1 = 2 ∧ zeroLocus k (piece i).1 ⊆ (U : Set _)}
  have each (i : Fin l.length) : (exceptional i).Finite ∧ (exceptional i).ncard ≤ 6 := by
    by_cases surf : (piece i).2.1 = 2
    · let Z := zeroLocus k (piece i).1
      let A := Submodule.span k Z
      obtain ⟨prime, _, deg, _⟩ := good _ (l.get_mem i)
      have le := affineDim_mono (Submodule.subset_span : Z ⊆ (A : Set _))
      have dz : affineDim Z = (3:ℕ) := by
        change affineDim (zeroLocus k (piece i).1) = _
        rw [affineDim, vanishingIdeal_zeroLocus_eq_radical, prime.2.1.radical,
          coneDimension_of_dimDegree _ prime deg, surf]
      rw [subspace_affineDim, dz] at le
      have two : 2 ≤ finrank k A := (by decide : 2 ≤ 3).trans (by exact_mod_cast le)
      have bound := fourfoldThreeSpaces_containing hom irr rank A two
      have incl : exceptional i ⊆ {U ∈ S | A ≤ U} := fun U h ↦ ⟨h.1, Submodule.span_le.mpr h.2.2⟩
      exact ⟨bound.1.subset incl, (Set.ncard_le_ncard incl bound.1).trans bound.2⟩
    · have empty : exceptional i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ surf h.2.1
      simp [empty]
  have length : l.length ≤ 192 := by
    calc
      l.length = ∑ _ : Fin l.length, 1 := by simp
      _ ≤ ∑ i : Fin l.length, (piece i).2.2 := Finset.sum_le_sum fun i _ ↦ (good _ (l.get_mem i)).2.1
      _ = (l.map (fun t ↦ t.2.2)).sum := by
        rw [← List.sum_ofFn]
        exact congrArg List.sum (l.ofFn_getElem_eq_map (fun t ↦ t.2.2))
      _ ≤ _ := total
  let E := ⋃ i, exceptional i
  have eCount : E.Finite ∧ E.ncard ≤ 1152 := by
    have h := finite_ncard_of_cover E exceptional (fun _ ↦ 6) (fun _ hx ↦ Set.mem_iUnion.mp hx) each
    refine ⟨h.1, h.2.trans ?_⟩
    simpa using Nat.mul_le_mul_right 6 length
  let R := S \ E
  have transverse (U) (hu : U ∈ R) :
      let T := {V ∈ S | U ⊔ V = ⊤}
      T.Finite ∧ T.ncard ≤ 1152 := by
    have proper (t) (ht : t ∈ l) (surf : t.2.1 = 2) (inside : zeroLocus k t.1 ⊆ (U : Set _)) : False := by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact hu.2 (Set.mem_iUnion.mpr ⟨i, hu.1, surf, inside⟩)
    have lines := singularSection_lines_count U l good cover proper
    exact fourfoldThreeSpaces_transverse hom irr rank U hu.1 (b := 192) ⟨lines.1, lines.2.trans total⟩
  have remaining := count_of_transverse_bound hom irr rank R (fun _ h ↦ h.1) 1152 transverse
  have incl : S ⊆ E ∪ R := fun U hu ↦ (em (U ∈ E)).imp_right fun h ↦ ⟨hu, h⟩
  exact ncard_union_cover incl eCount remaining

end DimensionGrowth
