/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSectionLines
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Incidences between projective three-spaces on an integral cubic
fourfold. Two distinct members either span the ambient space and meet
along a singular line, or span a hyperplane and meet in a plane. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

def fourfoldThreeSpaces (F : Poly k 6) : Set (Submodule k (Vec k 6)) :=
  {U | finrank k U = 4 ∧ ∀ x ∈ U, eval x F = 0}

theorem fourfoldThreeSpaces_containing [Infinite k] {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (rank : 5 ≤ effective F) (W : Submodule k (Vec k 6)) (hw : 2 ≤ finrank k W) :
    let T := {V ∈ fourfoldThreeSpaces F | W ≤ V}
    T.Finite ∧ T.ncard ≤ 6 := by
  simpa only [fourfoldThreeSpaces, Set.mem_ofPred_eq, and_assoc, and_left_comm, and_comm] using
    containedThreeSpaces_through_line hom irr rank W hw

theorem linearForm_on_proper_subspace {n : ℕ} (H : Submodule k (Vec k n)) (proper : H ≠ ⊤) :
    ∃ L : Poly k n, L.IsHomogeneous 1 ∧ L ≠ 0 ∧ ∀ x ∈ H, eval x L = 0 := by
  obtain ⟨f, nf, ker⟩ := H.exists_le_ker_of_lt_top proper.lt_top
  refine ⟨functionalPolynomial f, functionalPolynomial_hom f, ?_,
    fun x hx ↦ (eval_functionalPolynomial f x).trans (ker hx)⟩
  intro z
  apply nf
  apply LinearMap.ext
  intro x
  change f x = 0
  rw [← eval_functionalPolynomial, z, map_zero]

/-- Any proper linear subspace is contained in a hyperplane; its
intersection with the cubic has projective dimension three and degree
three in the hyperplane case. -/
theorem fourfoldThreeSpaces_in_hyperplane [Infinite k] {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (H : Submodule k (Vec k 6)) (proper : H ≠ ⊤) :
    let T := {V ∈ fourfoldThreeSpaces F | V ≤ H}
    T.Finite ∧ T.ncard ≤ 3 := by
  obtain ⟨L, lin, nz, van⟩ := linearForm_on_proper_subspace H proper
  let I := Ideal.span {F}
  have properCut : L ∉ I := by
    intro mem
    have deg := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nz
    rw [hom.totalDegree irr.ne_zero, lin.totalDegree nz] at deg
    omega
  have sec := section_dimDegree (d := 3) I (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) lin properCut (by decide)
  obtain ⟨fin, count⟩ := linearComponents_count _ sec
  have sub : {V ∈ fourfoldThreeSpaces F | V ≤ H} ⊆ {V : Submodule k (Vec k 6) | finrank k V = 4 ∧
      I ⊔ Ideal.span {L} ≤ vanishingIdeal k (V : Set (Vec k 6))} := by
    rintro V ⟨⟨rank, zero⟩, le⟩
    refine ⟨rank, sup_le ((Ideal.span_singleton_le_iff_mem _).mpr zero)
      ((Ideal.span_singleton_le_iff_mem _).mpr fun x hx ↦ ?_)⟩
    exact van x (le hx)
  exact ⟨fin.subset sub, (Set.ncard_le_ncard sub fin).trans (by simpa using count)⟩

/-- The two alternatives for a third member meeting each of two
adjacent three-spaces in at least a plane. -/
theorem adjacentThreeSpaces_alternative (U V W : Submodule k (Vec k 6))
    (ru : finrank k U = 4) (rv : finrank k V = 4) (rw' : finrank k W = 4)
    (ne : U ≠ V) (uv : U ⊔ V ≠ ⊤) (uw : U ⊔ W ≠ ⊤) (vw : V ⊔ W ≠ ⊤) :
    W ≤ U ⊔ V ∨ U ⊓ V ≤ W := by
  by_cases le : W ≤ U ⊔ V
  · exact Or.inl le
  right
  have small (A : Submodule k (Vec k 6)) (h : A ≠ ⊤) : finrank k A < 6 := by
    simpa [finrank_fin_fun] using Submodule.finrank_lt_finrank_of_lt h.lt_top
  have lt : U < U ⊔ V := lt_of_le_of_ne le_sup_left (fun eq ↦ ne (Submodule.eq_of_le_of_finrank_le
    (sup_eq_left.mp eq.symm) (ru.trans rv.symm).le).symm)
  have a := Submodule.finrank_lt_finrank_of_lt lt
  have b := Submodule.finrank_sup_add_finrank_inf_eq U V
  have c := Submodule.finrank_sup_add_finrank_inf_eq U W
  have d := Submodule.finrank_sup_add_finrank_inf_eq V W
  have e := small _ uv
  have g := small _ uw
  have h := small _ vw
  have mid : finrank k (U ⊓ V : Submodule k (Vec k 6)) = 3 := by omega
  let T := (U ⊔ V) ⊓ W
  have tSmall : finrank k T < 4 := by
    have strict : T < W := lt_of_le_of_ne inf_le_right (fun eq ↦ le (eq ▸ (inf_le_left : T ≤ U ⊔ V)))
    exact (Submodule.finrank_lt_finrank_of_lt strict).trans_eq rw'
  have tu : U ⊓ W = T := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ le_sup_left) (by omega)
  have tv : V ⊓ W = T := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ le_sup_right) (by omega)
  have below : T ≤ U ⊓ V := le_inf (tu ▸ inf_le_left) (tv ▸ inf_le_left)
  have eq := Submodule.eq_of_le_of_finrank_le below (by rw [← tu, mid]; omega)
  exact eq ▸ (inf_le_right : T ≤ W)

/-- Every member spanning the ambient space with a given member meets
it along a singular line. At most six members use each such line. -/
theorem fourfoldThreeSpaces_transverse [Infinite k] {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (rank : 5 ≤ effective F) (U : Submodule k (Vec k 6)) (hu : U ∈ fourfoldThreeSpaces F)
    {b : ℕ} (lines : let T := {W : Submodule k (Vec k 6) | finrank k W = 2 ∧ W ≤ U ∧ (W : Set _) ⊆ singularCone F}
      T.Finite ∧ T.ncard ≤ b) :
    let S := {V ∈ fourfoldThreeSpaces F | U ⊔ V = ⊤}
    S.Finite ∧ S.ncard ≤ b*6 := by
  classical
  let T := {W : Submodule k (Vec k 6) | finrank k W = 2 ∧ W ≤ U ∧ (W : Set _) ⊆ singularCone F}
  let _ := lines.1.fintype
  have h := finite_ncard_of_cover {V ∈ fourfoldThreeSpaces F | U ⊔ V = ⊤}
    (fun w : T ↦ {V ∈ fourfoldThreeSpaces F | w.val ≤ V}) (fun _ ↦ 6) (by
      rintro V ⟨hv, span⟩
      have dim := Submodule.finrank_sup_add_finrank_inf_eq U V
      rw [span, finrank_top, finrank_fin_fun, hu.1, hv.1] at dim
      exact ⟨⟨U ⊓ V, by omega, inf_le_left, containedSpaces_intersection_singular U V hu.2 hv.2 span⟩,
        hv, inf_le_right⟩) (fun w ↦ fourfoldThreeSpaces_containing hom irr rank w.val w.property.1.ge)
  refine ⟨h.1, h.2.trans ?_⟩
  simpa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using Nat.mul_le_mul_right 6 lines.2

end DimensionGrowth
