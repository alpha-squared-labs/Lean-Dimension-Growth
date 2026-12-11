/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Models
import all DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.PlaneIntersection
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointSmallBase
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Interpolation by plane quadrics at up to three distinct projective
points bounds the fibres of any system of at least five ternary quadrics.
All bounds hold over the given field, including in positive characteristic. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {f : ℕ}

private abbrev PlaneQuadrics (k : Type) [Field k] := homogeneousSubmodule (Fin 3) k 2

private theorem planeQuadrics_rank : finrank k (PlaneQuadrics k) = 6 := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  decide

private def ternaryCombination (M : NormalForms k 3 f) : Vec k f →ₗ[k] PlaneQuadrics k :=
  (Fintype.linearCombination k M.outputs).codRestrict _ (fun v ↦ by
    rw [Fintype.linearCombination_apply]
    exact (PlaneQuadrics k).sum_mem fun i _ ↦ (PlaneQuadrics k).smul_mem _ (M.quadratic i))

private theorem ternaryCombination_injective (M : NormalForms k 3 f) :
    Function.Injective (ternaryCombination M) :=
  LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x h ↦
    funext (Fintype.linearIndependent_iff.mp M.independent x (congrArg Subtype.val h)))

/-- Six is the maximum possible number of independent ternary quadrics. -/
theorem ternaryOutputs_le_six (M : NormalForms k 3 f) : f ≤ 6 := by
  simpa only [finrank_fin_fun, planeQuadrics_rank] using
    (LinearMap.finrank_le_finrank_of_injective (f := ternaryCombination M) (ternaryCombination_injective M))

private theorem quadraticSeparator (S : Finset (Point k 3)) (size : S.card ≤ 3) (x : S) :
    ∃ P : PlaneQuadrics k, eval x.val.rep P.val ≠ 0 ∧
      ∀ y : S, y ≠ x → eval y.val.rep P.val = 0 := by
  classical
  let others := Finset.univ.erase x
  obtain ⟨j, hj⟩ : ∃ j, x.val.rep j ≠ 0 := by
    by_contra! zero
    exact x.val.rep_ne_zero (funext zero)
  have factors (y : S) : ∃ L : Poly k 3, L.IsHomogeneous 1 ∧ eval x.val.rep L ≠ 0 ∧
      (y ≠ x → eval y.val.rep L = 0) := by
    by_cases eq : y = x
    · exact ⟨X j, isHomogeneous_X _ _, by simpa using hj, fun ne ↦ (ne eq).elim⟩
    obtain ⟨L, hom, pos, zero⟩ := separator x.val y.val (fun h ↦ eq (Subtype.ext h.symm))
    exact ⟨L, hom, pos, fun _ ↦ zero⟩
  choose L hom pos zero using factors
  have count : others.card ≤ 2 := by
    rw [show others.card = S.card - 1 by simp [others, Finset.card_erase_of_mem]]
    omega
  let P := (∏ y ∈ others, L y) * X j ^ (2 - others.card)
  have homogeneous : P.IsHomogeneous 2 := by
    have product : (∏ y ∈ others, L y).IsHomogeneous others.card := by
      simpa using IsHomogeneous.prod others L (fun _ ↦ 1) (fun y _ ↦ hom y)
    simpa only [Nat.add_sub_of_le count] using
      IsHomogeneous.mul product (isHomogeneous_X_pow (R := k) j (2 - others.card))
  refine ⟨⟨P, homogeneous⟩, ?_, ?_⟩
  · simp only [P, map_mul, map_prod, map_pow, eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun y _ ↦ pos y) (pow_ne_zero _ hj)
  · intro y ne
    simp only [P, map_mul, map_prod]
    rw [Finset.prod_eq_zero (show y ∈ others by simp [others, ne]) (zero y ne), zero_mul]

private theorem interpolation_dimension (M : NormalForms k 3 f) (S : Finset (Point k 3))
    (size : S.card ≤ 3) (V : Submodule k (Vec k f))
    (vanish : ∀ p ∈ S, ∀ v ∈ V, v ⬝ᵥ M.mapValue p.rep = 0) :
    S.card + finrank k V ≤ 6 := by
  classical
  let ev : PlaneQuadrics k →ₗ[k] (S → k) := LinearMap.pi fun p ↦
    (aeval (R := k) p.val.rep).toLinearMap.comp (PlaneQuadrics k).subtype
  have onto : Function.Surjective ev := by
    choose P nonzero atOther using quadraticSeparator S size
    have atPoint (p q : S) : ev (P p) q = eval q.val.rep (P p).val := rfl
    intro g
    refine ⟨∑ p, (g p / eval p.val.rep (P p).val) • P p, funext fun q ↦ ?_⟩
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atPoint]
    rw [Finset.sum_eq_single q (fun p _ hp ↦ by rw [atOther p q hp.symm, mul_zero]) (by simp),
      div_mul_cancel₀ _ (nonzero q)]
  let inclusion := (ternaryCombination M).comp V.subtype
  have kernel : inclusion.range ≤ ev.ker := by
    rintro _ ⟨v, rfl⟩
    apply funext
    intro p
    change eval p.val.rep (Fintype.linearCombination k M.outputs v.val) = 0
    simpa [Fintype.linearCombination_apply, smul_eq_C_mul, dotProduct, NormalForms.mapValue] using
      vanish p.val p.property v.val v.property
  have le := Submodule.finrank_mono kernel
  have injective : Function.Injective inclusion := (ternaryCombination_injective M).comp V.subtype_injective
  rw [LinearMap.finrank_range_of_inj injective] at le
  have total := ev.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_coe,
    planeQuadrics_rank] at total
  omega

/-- At most one projective point is a common zero of five or more
independent ternary quadrics. -/
theorem fiveTernary_base_subsingleton (M : NormalForms k 3 f) (large : 5 ≤ f) :
    M.base.Subsingleton := by
  classical
  intro x hx y hy
  by_contra ne
  let S : Finset (Point k 3) := {x, y}
  have size : S.card = 2 := by simp [S, ne]
  have rank := interpolation_dimension M S (by omega) ⊤ (by
    intro p hp v _
    have zero : M.mapValue p.rep = 0 := by
      rcases (show p = x ∨ p = y by simpa [S] using hp) with rfl | rfl
      · exact hx
      · exact hy
    rw [zero, dotProduct_zero])
  rw [finrank_top, finrank_fin_fun] at rank
  omega

/-- The outputs parallel to a nonzero target occupy at most two
projective source directions, even when the base point is included. -/
theorem fiveTernary_projectiveDirections (M : NormalForms k 3 f) (large : 5 ≤ f)
    (y : Vec k f) (ny : y ≠ 0) :
    let D := {p : Point k 3 | ∃ c : k, M.mapValue p.rep = c • y}
    D.Finite ∧ D.ncard ≤ 2 := by
  classical
  intro D
  let a := dotProductEquiv k _ y
  have codim := a.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr ny)
  rw [finrank_fin_fun] at codim
  change finrank k a.ker + 1 = f at codim
  have impossible (S : Finset (Point k 3)) (sub : ↑S ⊆ D) (size : S.card = 3) : False := by
    have rank := interpolation_dimension M S (by omega) a.ker (by
      intro p hp v hv
      obtain ⟨c, eq⟩ := sub hp
      rw [eq, dotProduct_smul, smul_eq_mul, dotProduct_comm]
      exact mul_eq_zero_of_right c hv)
    have cap : 3 + finrank k a.ker ≤ 6 := size ▸ rank
    omega
  have finite : D.Finite := by
    by_contra inf
    obtain ⟨S, sub, size⟩ := Set.Infinite.exists_subset_card_eq inf 3
    exact impossible S sub size
  refine ⟨finite, ?_⟩
  by_contra! lt
  obtain ⟨T, sub, fin, size⟩ := Set.exists_subset_ncard_eq lt
  exact impossible fin.toFinset (by simpa using sub) ((Set.ncard_eq_toFinset_card T fin).symm.trans size)

private theorem quadraticMap_smul {t : ℕ} (M : NormalForms k t f) (a : k) (x : Vec k t) :
    M.mapValue (a • x) = a^2 • M.mapValue x :=
  funext fun i ↦ (M.quadratic i).eval_smul a x

private theorem quadraticMap_zero {t : ℕ} (M : NormalForms k t f) : M.mapValue 0 = 0 := by
  simpa using quadraticMap_smul M 0 0

/-- The entire affine common zero set is a linear subspace of dimension
at most one, also when its projectivization is empty. -/
theorem fiveTernary_zeroFibre (M : NormalForms k 3 f) (large : 5 ≤ f) :
    ∃ v : Vec k 3, M.fiber 0 = (k ∙ v : Set _) := by
  obtain ⟨v, radial⟩ := normalForms_radialBase_of_subsingleton M (fiveTernary_base_subsingleton M large)
  have into (x : Vec k 3) (h : M.mapValue x = 0) : x ∈ k ∙ v := radial x fun i ↦ congrFun h i
  by_cases root : M.mapValue v = 0
  · refine ⟨v, Set.Subset.antisymm (fun x hx ↦ into x hx) ?_⟩
    rintro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change M.mapValue (a • v) = 0
    rw [quadraticMap_smul, root, smul_zero]
  · refine ⟨0, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (into x hx)
      have eq : a^2 • M.mapValue v = 0 := (quadraticMap_smul M a v).symm.trans hx
      have zero : a = 0 := by
        by_contra ne
        exact smul_ne_zero (pow_ne_zero 2 ne) root eq
      rw [zero, zero_smul]
      exact Submodule.zero_mem _
    · intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change M.mapValue (a • (0 : Vec k 3)) = 0
      rw [smul_zero, quadraticMap_zero]

/-- On each nonzero affine level there are at most two projective
directions and at most two lifts in each direction. -/
theorem fiveTernary_nonzeroFibre (M : NormalForms k 3 f) (large : 5 ≤ f)
    (y : Vec k f) (ny : y ≠ 0) : CardBound (M.fiber y) 4 := by
  classical
  let D := {p : Point k 3 | ∃ c : k, M.mapValue p.rep = c • y}
  obtain ⟨fin, size⟩ := fiveTernary_projectiveDirections M large y ny
  let T (p : D) := {x : Vec k 3 | x ∈ M.fiber y ∧ x ∈ k ∙ p.val.rep}
  have cover (x) (hx : x ∈ M.fiber y) : ∃ p, x ∈ T p := by
    have ne : x ≠ 0 := fun eq ↦ ny ((show M.mapValue x = y from hx).symm.trans (eq ▸ quadraticMap_zero M))
    let p := Projectivization.mk k x ne
    obtain ⟨c, rep⟩ := Projectivization.exists_smul_eq_mk_rep k x ne
    change (c : k) • x = p.rep at rep
    have member : p ∈ D := ⟨(c : k)^2, by rw [← rep, quadraticMap_smul, show M.mapValue x = y from hx]⟩
    refine ⟨⟨p, member⟩, hx, Submodule.mem_span_singleton.mpr ⟨(c : k)⁻¹, ?_⟩⟩
    rw [← rep, inv_smul_smul₀ c.ne_zero]
  obtain ⟨i, nonzero⟩ := Function.ne_iff.mp ny
  change y i ≠ 0 at nonzero
  have each (p : D) : CardBound (T p) 2 := by
    rcases (T p).eq_empty_or_nonempty with empty | ⟨w, hw⟩
    · simp [CardBound, empty]
    obtain ⟨s, sw⟩ := Submodule.mem_span_singleton.mp hw.2
    have level (z : Vec k 3) (hz : z ∈ M.fiber y) (a : k) (az : a • p.val.rep = z) :
        a^2 * eval p.val.rep (M.outputs i) = y i := by
      rw [← (M.quadratic i).eval_smul, az]
      exact congrFun (show M.mapValue z = y from hz) i
    have atW := level w hw.1 s sw
    have hit : eval p.val.rep (M.outputs i) ≠ 0 := fun h ↦ nonzero (by simpa [h] using atW.symm)
    have sub : T p ⊆ ({w, -w} : Set _) := by
      intro z hz
      obtain ⟨a, az⟩ := Submodule.mem_span_singleton.mp hz.2
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hit ((level z hz.1 a az).trans atW.symm)) with h | h
      · exact Or.inl (az.symm.trans (h ▸ sw))
      · exact Or.inr (by rw [← az, h, neg_smul, sw]; rfl)
    have pair := (Set.finite_singleton (-w)).insert w
    have cap : ({w,-w} : Set _).ncard ≤ 2 := by simpa using Set.ncard_insert_le w ({-w} : Set _)
    exact ⟨pair.subset sub, Nat.cast_le.mpr ((Set.ncard_le_ncard sub pair).trans cap)⟩
  simpa only [show (2 : ℝ)*2 = 4 by norm_num] using
    cardBound_of_set_cover (a := 2) ⟨fin, by exact_mod_cast size⟩ (M.fiber y) T cover (by norm_num) each

end DimensionGrowth
