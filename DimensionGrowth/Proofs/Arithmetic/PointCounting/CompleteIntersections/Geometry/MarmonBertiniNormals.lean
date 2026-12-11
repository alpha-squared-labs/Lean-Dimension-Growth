/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonSmoothSections
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistHyperplaneCutLoci
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussMinimalImage
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilSingularLocus

/-! The exceptional normals in one step of Bertini slicing. The two
geometric failures are a hyperplane retaining a top component and a
hyperplane tangent at a regular projective point. The estimates apply
over the algebraic closure in arbitrary characteristic. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.Marmon
variable {k : Type} [Field k] {n r : ℕ}

private theorem locus_complexity (fs : Fin r → Poly k n) {b : ℕ} (deg : ∀ i, (fs i).totalDegree ≤ b) :
    complexity (locus fs) (n + max r b + 1) := by
  let U : Chart k n := ⟨List.ofFn fs, []⟩
  have eq : U.carrier = locus fs := by ext x; simp [U, Chart.carrier, locus]
  rw [←eq]
  apply Chart.complexity_carrier
  exact ⟨by simp [U], by simpa [U] using fun i ↦ (deg i).trans (le_max_right r b)⟩

/-- One uniform bound for the equations defining the singular cone,
including all maximal minors in positive characteristic. -/
theorem singularCI_complexity (n r b : ℕ) : ∃ B, ∀ (k : Type) [Field k]
    (fs : Fin r → Poly k n) (ds : Fin r → ℕ), (∀ i, (fs i).IsHomogeneous (ds i+1)) →
    (∀ i, ds i+1 ≤ b) → complexity (singularCI fs) B := by
  let J := (Fin r ↪ Fin r) × (Fin r ↪ Fin n)
  let N := r + Fintype.card J
  refine ⟨n + max N (max b (r*b)) + 1, ?_⟩
  intro k _ fs ds hom bound
  let e := (Fintype.equivFin J).symm
  let gs := Fin.append fs fun i ↦ Katz.minor fs (e i).1 (e i).2
  have eq : locus gs = singularCI fs := by
    rw [← Katz.equations_locus, zeroLocus_span]
    ext x
    change (∀ i, eval x (gs i) = 0) ↔ ∀ f ∈ Katz.equations fs, aeval x f = 0
    rw [Fin.forall_fin_add]
    simp only [gs, Fin.append_left, Fin.append_right, Katz.equations, Set.forall_mem_union,
      Set.forall_mem_range, aeval_eq_eval]
    apply and_congr_right
    intro _
    exact ⟨fun h j ↦ by obtain ⟨i,rfl⟩ := e.surjective j; exact h i, fun h i ↦ h (e i)⟩
  rw [←eq]
  apply locus_complexity
  intro i
  cases i using Fin.addCases with
  | left i =>
    simpa only [gs, Fin.append_left] using
      (((hom i).totalDegree_le.trans (bound i)).trans (le_max_left b (r*b)))
  | right i =>
    simp only [gs, Fin.append_right]
    apply (Katz.homogeneous_minor hom ..).totalDegree_le.trans
    apply le_trans _ (le_max_right b (r*b))
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
      (Nat.le_succ _).trans (bound ((e i).1 j)))

/-- Project the bad affine hyperplanes (normal and offset) to their
normal. The codimension-two bound before projection leaves one full
codimension even when the offset is prescribed to be zero. -/
theorem fullCutNormals (n b d : ℕ) (positive : 0 < d) : ∃ B, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (S : Set (Vec k (n+1))), complexity S b → dimAtMost S d →
    ∃ Y : Set (Vec k (n+1)), complexity Y B ∧ dimAtMost Y n ∧
    ∀ v ∉ Y, dimAtMost {x ∈ S | dot v x = 0} (d-1 : ℕ) := by
  obtain ⟨A, _, _, test⟩ := topTwist_cutLociComplexity (n+1) b 0 d
  obtain ⟨B, proj⟩ := constructibleCoordinateImage_bound _ _ (b := A) (Fin.castAdd 1 (n := n+1))
  refine ⟨B, ?_⟩
  intro k _ _ S cx cap
  let X := {v | affineDim (topTwistHyperplaneCut S v) = d}
  let Y := (fun v : Vec k ((n+1)+1) ↦ v ∘ Fin.castAdd 1) '' X
  refine ⟨Y, proj k X (test k S 0 cx (by simp)).1,
    coordinateImage_dimAtMost (topTwist_fullCutDimension S cap positive) _, ?_⟩
  intro v outside
  let T := {x ∈ S | dot v x = 0}
  rcases dimAtMost_subset (show T ⊆ S from fun _ h ↦ h.1) cap with empty | ⟨e, dim, small⟩
  · exact Or.inl empty
  have ne : e ≠ d := by
    rintro rfl
    let w := Fin.append v (0 : Vec k 1)
    have front_eq : front w = v := funext (Fin.append_left v _)
    have same : topTwistHyperplaneCut S w = T := by
      ext x
      simp only [topTwistHyperplaneCut, Set.mem_ofPred_eq, front_eq, T, w,
        show Fin.append v (0 : Vec k 1) (Fin.last (n+1)) = 0 from Fin.append_right v _ 0]
    exact outside ⟨w, (congrArg affineDim same).trans dim, front_eq⟩
  exact Or.inr ⟨e, dim, by omega⟩

private def conormalMap (fs : Fin r → Poly k n) (j : Fin n) : Poly k (n+r) :=
  ∑ i, X (i.natAdd n) * rename (Fin.castAdd r) (pderiv j (fs i))

private theorem conormalMap_eval (fs : Fin r → Poly k n) (x : Vec k n) (a : Vec k r) (j : Fin n) :
    eval (Fin.append x a) (conormalMap fs j) = ∑ i, a i * eval x (pderiv j (fs i)) := by
  have head : Fin.append x a ∘ Fin.castAdd r = x := funext (Fin.append_left x a)
  simp [conormalMap, -Fin.natAdd_eq_addNat, eval_rename, head]

/-- The affine variety of normals to projective tangent spaces is
contained in a constructible set of dimension at most n−1 and of
uniform complexity. The argument does not require separability of the
Gauss map or nonsingularity at every point. -/
theorem tangentNormals (n r b : ℕ) (hr : r < n+1) : ∃ B, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (fs : Fin r → Poly k (n+1)) (ds : Fin r → ℕ), (∀ i, (fs i).IsHomogeneous (ds i+1)) →
    (∀ i, ds i+1 ≤ b) → dimAtMost (locus fs) (n+1-r : ℕ) →
    ∃ Y : Set (Vec k (n+1)), complexity Y B ∧ dimAtMost Y n ∧
      ∀ x ∈ locus fs, x ≠ 0 → ∀ v ∈ Submodule.span k (Set.range (jacobian fs x).row), v ∈ Y := by
  let u := (n+1) + max (r+1) (max b 1) + 1
  obtain ⟨D, image⟩ := parametrizedImage_complexity (n+1) r (n+1) u (1+b)
  refine ⟨(n+1)+(n+1)*D, ?_⟩
  intro k _ _ fs ds hom bound cap
  let patch (j : Fin (n+1)) := {x ∈ locus fs | x j = 1}
  let T (j : Fin (n+1)) := parametrizedImage (patch j) (conormalMap fs)
  have patchCx (j) : complexity (patch j) u := by
    let gs : Fin (r+1) → Poly k (n+1) := Fin.cons (X j - C 1) fs
    have eq : patch j = locus gs := by ext x; simp [gs, patch, locus, Fin.forall_fin_succ, sub_eq_zero, and_comm]
    rw [eq]
    apply locus_complexity
    exact Fin.cases ((totalDegree_sub ..).trans (by simp)) fun i ↦
      ((hom i).totalDegree_le.trans (bound i)).trans (le_max_left ..)
  have pdim (j) : dimAtMost (patch j) (n-r : ℕ) := by
    rw [show n+1-r = n-r+1 by omega] at cap
    simpa only [patch, eval_X] using scalarStable_nonzeroLevel_dimension cap
      (fun a _ x hx i ↦ ((hom i).eval_smul a x).trans (by rw [hx i, mul_zero])) (X j) 1 (by simp)
  have deg (j) : (conormalMap fs j).totalDegree ≤ 1+b := by
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul ..).trans
    apply add_le_add (by simp)
    exact (totalDegree_rename_le ..).trans ((hom i).pderiv.totalDegree_le.trans ((Nat.le_succ _).trans (bound i)))
  refine ⟨⋃ j, T j, complexity_iUnion_fin T (fun j ↦ image k _ _ (patchCx j) deg),
    dimAtMost_iUnion_fin T (fun j ↦ dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension ..).trans
      ((add_le_add_left (affineDim_le_of_dimAtMost (pdim j)) r).trans_eq (by norm_cast; omega)))), ?_⟩
  intro x hx nonzero v inSpan
  obtain ⟨j, hj⟩ := Function.ne_iff.mp nonzero
  change x j ≠ 0 at hj
  let c := (x j)⁻¹
  have cp : c ≠ 0 := inv_ne_zero hj
  obtain ⟨a, sum⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp inSpan
  apply Set.mem_iUnion.mpr
  refine ⟨j, c • x, ⟨fun i ↦ ((hom i).eval_smul c x).trans (by rw [hx i, mul_zero]),
    by simpa [c] using inv_mul_cancel₀ hj⟩, fun i ↦ a i / c^(ds i), ?_⟩
  funext h
  rw [conormalMap_eval, ←sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change a i / c^(ds i) * eval (c • x) (pderiv h (fs i)) = a i * eval x (pderiv h (fs i))
  rw [((hom i).pderiv (i := h)).eval_smul, Nat.add_sub_cancel, ←mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ cp)]

private theorem cut_locus (fs : Fin r → Poly k n) (v : Vec k n) :
    locus (Fin.snoc fs (linForm v)) = {x ∈ locus fs | dot v x = 0} := by
  ext x
  simp [locus, Fin.forall_iff_succAbove (Fin.last r), dot, linForm, and_comm]

private theorem cut_singular (fs : Fin r → Poly k n) (v : Vec k n)
    (avoid : ∀ x ∈ locus fs, x ≠ 0 → v ∉ Submodule.span k (Set.range (jacobian fs x).row)) :
    singularCI (Fin.snoc fs (linForm v)) ⊆ {x ∈ singularCI fs | dot v x = 0} ∪ {0} := by
  rintro x ⟨on, bad⟩
  by_cases nonzero : x = 0
  · exact Or.inr nonzero
  have van := (cut_locus fs v).le on
  refine Or.inl ⟨⟨van.1, ?_⟩, van.2⟩
  by_contra! full
  let M := jacobian fs x
  have full' : M.rank = r := le_antisymm (by simpa using M.rank_le_card_height) full
  have independent : LinearIndependent k M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, M.finrank_span_range_row, full', Fintype.card_fin]
  have eq : (jacobian (Fin.snoc fs (linForm v)) x).row = Fin.snoc M.row v := by
    funext i j
    cases i using Fin.lastCases with
    | last => simp [jacobian, pderiv_linForm]
    | cast i => simp [jacobian, M]
  have all : LinearIndependent k (jacobian (Fin.snoc fs (linForm v)) x).row :=
    eq ▸ independent.finSnoc (avoid x van.1 nonzero)
  have high := all.rank_matrix
  rw [Fintype.card_fin] at high
  exact bad.ne high

private theorem expected_of_upper [IsAlgClosed k] {fs : Fin r → Poly k n}
    (van : ∀ i, eval 0 (fs i) = 0) (upper : dimAtMost (locus fs) (n-r : ℕ)) :
    affineDim (locus fs) = ↑(n-r) := by
  have lower := equations_lower (List.ofFn fs) (by simpa using van)
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, List.length_ofFn] at lower
  change (n : WithBot ℕ∞) ≤ affineDim (locus fs) + ↑r at lower
  rcases upper with empty | ⟨d, dim, cap⟩
  · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp empty) 0 van)
  · rw [dim] at lower ⊢
    have hi : n ≤ d+r := by exact_mod_cast lower
    exact_mod_cast (show d = n-r by omega)

/-- Outside a proper, uniformly bounded set of normals, one new
hyperplane has the expected dimension and lowers a positive upper
bound on the dimension of the singular cone by one. -/
theorem bertiniCutNormals (n r b s : ℕ) (hr : r < n+1) (hs : 0 < s) :
    ∃ B, ∀ (k : Type) [Field k] [IsAlgClosed k] (fs : Fin r → Poly k (n+1)) (ds : Fin r → ℕ),
    (∀ i, (fs i).IsHomogeneous (ds i+1)) → (∀ i, ds i+1 ≤ b) →
    affineDim (locus fs) = ↑(n+1-r) → dimAtMost (singularCI fs) s →
    ∃ Y : Set (Vec k (n+1)), complexity Y B ∧ dimAtMost Y n ∧ ∀ v ∉ Y,
      affineDim (locus (Fin.snoc fs (linForm v))) = ↑(n-r) ∧
        dimAtMost (singularCI (Fin.snoc fs (linForm v))) (s-1 : ℕ) := by
  obtain ⟨c, cs⟩ := singularCI_complexity (n+1) r b
  obtain ⟨a, first⟩ := fullCutNormals n ((n+1)+max r b+1) (n+1-r) (by omega)
  obtain ⟨d, second⟩ := fullCutNormals n c s hs
  obtain ⟨h, tangent⟩ := tangentNormals n r b hr
  refine ⟨a+d+h, ?_⟩
  intro k _ _ fs ds hom bound dim singular
  have cap := dimAtMost_of_affineDim_le _ dim.le
  obtain ⟨X, cx, dx, cut⟩ := first k _ (locus_complexity fs fun i ↦ (hom i).totalDegree_le.trans (bound i)) cap
  obtain ⟨S, cs, ds', over⟩ := second k _ (cs k fs ds hom bound) singular
  obtain ⟨T, ct, dt, avoid⟩ := tangent k fs ds hom bound cap
  refine ⟨X ∪ S ∪ T, complexity_union_add (complexity_union_add cx cs) ct, dimAtMost_union (dimAtMost_union dx ds') dt, ?_⟩
  intro v outside
  have lower (i) : eval 0 (fs i) = 0 := by rw [eval_zero]; exact (hom i).coeff_eq_zero (by simp)
  constructor
  · rw [show n-r = (n+1)-(r+1) by omega]
    apply expected_of_upper
    · intro i
      cases i using Fin.lastCases with
      | last => simp [linForm]
      | cast i => simpa using lower i
    · rw [cut_locus, show (n+1)-(r+1)=(n+1-r)-1 by omega]
      exact cut v fun hv ↦ outside (Or.inl (Or.inl hv))
  · apply dimAtMost_subset (cut_singular fs v (fun x hx nz hv ↦ outside (Or.inr (avoid x hx nz v hv))))
    apply dimAtMost_union (over v fun hv ↦ outside (Or.inl (Or.inr hv)))
    exact dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost
      (dimAtMost_zero_of_finite (Set.finite_singleton _))).trans (by exact_mod_cast Nat.zero_le (s-1)))

end DimensionGrowth.Marmon
