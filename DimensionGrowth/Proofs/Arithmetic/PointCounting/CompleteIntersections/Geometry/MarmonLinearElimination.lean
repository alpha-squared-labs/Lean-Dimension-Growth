/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonJacobianCharts
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Elimination of a degree-one equation over the ground field. The
hyperplane frame retains its image after geometric base change. Its
Jacobian is the restriction of the remaining rows to that hyperplane. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
variable {k : Type} [Field k] {n r : ℕ}

private theorem normalKernel_baseChange (v : Vec k n) (nv : v ≠ 0) :
    baseSpace (dotProductEquiv k _ v).ker = (dotProductEquiv (Alg k) _ (extendVec (algebraMap k (Alg k)) v)).ker := by
  let φ := algebraMap k (Alg k)
  have ng : extendVec φ v ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nv
    exact fun h ↦ hi (φ.injective (by simpa [extendVec] using congrFun h i))
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change (∑ i, φ (v i) * φ (x i)) = 0
    simp only [← map_mul, ← map_sum]
    change φ (v ⬝ᵥ x) = 0
    rw [show v ⬝ᵥ x = 0 from hx, map_zero]
  · have h := (dotProductEquiv k _ v).finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr nv)
    have g := (dotProductEquiv (Alg k) _ (extendVec φ v)).finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv (Alg k) _).map_ne_zero_iff.mpr ng)
    rw [baseSpace_finrank]
    simp only [finrank_fin_fun] at h g
    exact Nat.le_of_eq (Nat.add_right_cancel (g.trans h.symm))

section Hyperplane
variable (fs : Fin (r+1) → Poly k (n+1)) (a : Fin (r+1)) (v : Vec k (n+1))
    (L : Vec k n →ₗ[k] Vec k (n+1))
local notation "gs" => fun j : Fin r ↦ linearPullback L (fs (a.succAbove j))
local notation "U" => (dotProductEquiv k _ v).ker

private theorem hyperplaneLocus_iff (eq : fs a = linForm v) (rangeL : L.range = U) (x : Vec k n) :
    x ∈ locus (gs) ↔ L x ∈ locus fs := by
  constructor
  · intro hx i
    rcases a.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩
    · have mem : L x ∈ U := rangeL ▸ L.mem_range_self x
      simpa [eq, linForm, dotProduct] using (show v ⬝ᵥ L x = 0 from mem)
    · exact (eval_linearPullback L x _).symm.trans (hx j)
  · intro hx i
    exact (eval_linearPullback L x _).trans (hx _)

private theorem hyperplaneLocus_range (eq : fs a = linForm v) (rangeL : L.range = U)
    {y : Vec k (n+1)} (on : y ∈ locus fs) : y ∈ L.range := by
  rw [rangeL]
  simpa [eq, linForm, dotProduct] using on a

private theorem hyperplaneLocus_dim (eq : fs a = linForm v) (inj : Function.Injective L) (rangeL : L.range = U) :
    affineDim (locus (gs)) = affineDim (locus fs) := by
  obtain ⟨J,inv⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have jl (x) : J (L x) = x := DFunLike.congr_fun inv x
  have lj (y) (hy : y ∈ locus fs) : L (J y) = y := by
    obtain ⟨x,rfl⟩ := hyperplaneLocus_range fs a v L eq rangeL hy
    rw [jl]
  have on := hyperplaneLocus_iff fs a v L eq rangeL
  exact le_antisymm (linearImage_dimension_le _ _ L J (fun x ↦ (on x).mp) (fun x _ ↦ jl x))
    (linearImage_dimension_le _ _ J L (fun y hy ↦ (on _).mpr ((lj y hy).symm ▸ hy)) lj)

private theorem hyperplaneLocus_card (ds : Fin (r+1) → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
    (eq : fs a = linForm v) (inj : Function.Injective L) (rangeL : L.range = U) :
    (projectiveLocus (gs)).ncard = (projectiveLocus fs).ncard := by
  let f := Projectivization.map L inj
  have gh (j : Fin r) := homogeneous_linearPullback L (hom (a.succAbove j))
  have on := hyperplaneLocus_iff fs a v L eq rangeL
  have mem (p : Point k n) : f p ∈ projectiveLocus fs ↔ p ∈ projectiveLocus (gs) := by
    induction p using Projectivization.ind with
    | h x hx =>
      rw [show f _ = _ from Projectivization.map_mk L inj x hx, projectiveLocus_mk_iff hom,
        projectiveLocus_mk_iff gh]
      exact (on x).symm
  let into (p : projectiveLocus (gs)) : projectiveLocus fs := ⟨f p, (mem p).mpr p.property⟩
  have onto : Function.Surjective into := by
    intro ⟨p,hp⟩
    obtain ⟨x,hx⟩ := hyperplaneLocus_range fs a v L eq rangeL hp
    have nz : x ≠ 0 := by rintro rfl; exact p.rep_ne_zero (hx.symm.trans L.map_zero)
    have repr : f (Projectivization.mk k x nz) = p := (Projectivization.map_mk L inj x nz).trans
      (by simp [hx])
    exact ⟨⟨_, (mem _).mp (repr.symm ▸ hp)⟩, Subtype.ext repr⟩
  simpa only [← Nat.card_coe_set_eq] using Nat.card_congr
    (Equiv.ofBijective into ⟨fun _ _ h ↦ Subtype.ext (Projectivization.map_injective L inj (congrArg Subtype.val h)), onto⟩)

private theorem hyperplaneSingular_image (eq : fs a = linForm v) (rangeL : L.range = U)
    (x : Vec k n) (hx : x ∈ singularCI (gs)) : L x ∈ singularCI fs := by
  have on := (hyperplaneLocus_iff fs a v L eq rangeL x).mp hx.1
  refine ⟨on, ?_⟩
  by_contra! full
  let A := jacobian fs (L x)
  have sur : Function.Surjective A.mulVecLin := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_range_mulVecLin, finrank_fin_fun]
      exact le_antisymm (by simpa using A.rank_le_card_height) full))
  let B := jacobian (gs) x
  let rows := A.submatrix a.succAbove id
  have chain : B = rows * L.toMatrix' := Matrix.ext fun i j ↦ gradientAt_linearPullback L (fs (a.succAbove i)) x j
  have surB : Function.Surjective B.mulVecLin := by
    intro z
    obtain ⟨y,hy⟩ := sur (a.insertNth 0 z)
    have vy : v ⬝ᵥ y = 0 := by
      have h := congrFun hy a
      simpa [A, jacobian, eq, mulVec, dotProduct, pderiv_linForm] using h
    obtain ⟨u,hu⟩ : y ∈ L.range := rangeL ▸ (show y ∈ U from vy)
    refine ⟨u, ?_⟩
    change B *ᵥ u = z
    rw [chain, ← mulVec_mulVec, L.toMatrix'_mulVec, hu]
    funext i
    change (A *ᵥ y) (a.succAbove i) = z i
    simpa only [Matrix.mulVecLin_apply, Fin.insertNth_apply_succAbove] using congrFun hy (a.succAbove i)
  have rank : B.rank = r := by rw [← finrank_range_mulVecLin, LinearMap.range_eq_top.mpr surB, finrank_top, finrank_fin_fun]
  exact (Nat.ne_of_lt hx.2) rank

end Hyperplane

/-- Remove any prescribed nonzero linear equation. The projective point
count is unchanged over the original field. Geometrically the cone
dimension is unchanged and the singular-cone bound descends. -/
theorem eliminateLinearEquation (fs : Fin (r+1) → Poly k (n+1)) (ds : Fin (r+1) → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i)) (a : Fin (r+1)) (one : ds a = 1) (nz : fs a ≠ 0) :
    ∃ gs : Fin r → Poly k n, (∀ i, (gs i).IsHomogeneous (ds (a.succAbove i))) ∧
      (projectiveLocus gs).ncard = (projectiveLocus fs).ncard ∧
      affineDim (locus (fun i ↦ geometric (gs i))) = affineDim (locus (fun i ↦ geometric (fs i))) ∧
      ∀ t : ℕ, dimAtMost (singularCI (fun i ↦ geometric (fs i))) t →
        dimAtMost (singularCI (fun i ↦ geometric (gs i))) t := by
  obtain ⟨v,eq⟩ := homogeneous_one (one ▸ hom a)
  have nv : v ≠ 0 := by rintro rfl; apply nz; simp [eq,linForm]
  let U := (dotProductEquiv k _ v).ker
  have width := (dotProductEquiv k _ v).finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr nv)
  rw [finrank_fin_fun] at width
  let b := finBasisOfFinrankEq k U (Nat.add_right_cancel width : finrank k U = n)
  let L := frameEmbedding b
  have rangeL : L.range = U := by rw [show L = U.subtype.comp b.equivFun.symm.toLinearMap from rfl,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr b.equivFun.symm.surjective), Submodule.range_subtype]
  let φ := algebraMap k (Alg k)
  let G := (L.toMatrix'.map φ).mulVecLin
  obtain ⟨inj,rangeG⟩ := frameEmbedding_baseChange b
  have imageG : G.range = (dotProductEquiv (Alg k) _ (extendVec φ v)).ker :=
    rangeG.trans (normalKernel_baseChange v nv)
  let f := fun i ↦ geometric (fs i)
  have row : f a = linForm (extendVec φ v) := by simp [f,geometric,eq,linForm,extendVec,φ]
  let gs := fun j ↦ linearPullback L (fs (a.succAbove j))
  have base : (fun j ↦ geometric (gs j)) = fun j ↦ linearPullback G (f (a.succAbove j)) :=
    funext fun _ ↦ linearPullback_baseChange φ L _
  refine ⟨gs, fun j ↦ homogeneous_linearPullback L (hom _), hyperplaneLocus_card fs a v L ds hom eq
    (frameEmbedding_injective b) rangeL, ?_, ?_⟩
  · rw [base]
    exact hyperplaneLocus_dim f a _ G row inj imageG
  · intro t small
    obtain ⟨J,inv⟩ := G.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
    rw [base]
    apply dimAtMost_of_affineDim_le _
    exact (linearImage_dimension_le _ _ G J (hyperplaneSingular_image f a _ G row imageG)
      (fun x _ ↦ DFunLike.congr_fun inv x)).trans (affineDim_le_of_dimAtMost small)

/-- In the expected codimension, deleting any one of the positive-degree
equations would raise the lower dimension bound. In particular none is zero. -/
theorem equation_ne_zero_of_expected {m l : ℕ} (room : l+1 ≤ m) (fs : Fin (l+1) → Poly k m)
    (ds : Fin (l+1) → ℕ) (pos : ∀ i, 0 < ds i) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
    (dim : affineDim (locus (fun i ↦ geometric (fs i))) = ↑(m-(l+1))) (a : Fin (l+1)) : fs a ≠ 0 := by
  intro zero
  let f := fun i ↦ geometric (fs i)
  let g := fun j ↦ f (a.succAbove j)
  have same : locus g = locus f := by
    ext x
    refine ⟨fun h i ↦ ?_, fun h j ↦ h (a.succAbove j)⟩
    rcases a.eq_self_or_eq_succAbove i with rfl | ⟨j,rfl⟩
    · simp [f,geometric,zero]
    · exact h j
  have origin (j : Fin l) : eval 0 (g j) = 0 := by
    rw [eval_zero]
    apply ((hom (a.succAbove j)).map (algebraMap k (Alg k))).coeff_eq_zero
    simpa using (pos (a.succAbove j)).ne
  have low := equations_lower (List.ofFn g) (by simpa only [List.forall_mem_ofFn_iff] using origin)
  simp only [List.forall_mem_ofFn_iff, List.length_ofFn] at low
  change (m : WithBot ℕ∞) ≤ affineDim (locus g) + l at low
  rw [same, dim] at low
  have : m ≤ (m-(l+1))+l := by exact_mod_cast low
  omega

/-- Eliminate all linear equations over the ground field. The residual
multidegree is a subfamily of the original one, the expected dimension
is preserved, and every geometric singular-dimension bound descends.
The index map records exactly which degrees remain. -/
theorem reduceToNonlinear (n r : ℕ) (room : r < n) (fs : Fin r → Poly k n) (ds : Fin r → ℕ)
    (pos : ∀ i, 0 < ds i) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
    (dim : affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r)) :
    ∃ (m l : ℕ) (idx : Fin l ↪ Fin r) (gs : Fin l → Poly k m),
      m ≤ n ∧ l ≤ r ∧ l < m ∧ m-l = n-r ∧
      (∀ j, 2 ≤ ds (idx j) ∧ (gs j).IsHomogeneous (ds (idx j))) ∧
      (projectiveLocus gs).ncard = (projectiveLocus fs).ncard ∧
      affineDim (locus (fun j ↦ geometric (gs j))) = ↑(m-l) ∧
      ∀ t : ℕ, dimAtMost (singularCI (fun i ↦ geometric (fs i))) t →
        dimAtMost (singularCI (fun j ↦ geometric (gs j))) t := by
  induction r generalizing n with
  | zero =>
    exact ⟨n, 0, Function.Embedding.refl _, fs, le_rfl, le_rfl, room, rfl, fun j ↦ Fin.elim0 j, rfl, dim, fun _ h ↦ h⟩
  | succ r ih =>
    by_cases nonlinear : ∀ i, 2 ≤ ds i
    · exact ⟨n, r+1, Function.Embedding.refl _, fs, le_rfl, le_rfl, room, rfl,
        fun i ↦ ⟨nonlinear i, hom i⟩, rfl, dim, fun _ h ↦ h⟩
    obtain ⟨a,low⟩ := not_forall.mp nonlinear
    have one : ds a = 1 := by have := pos a; omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have nz := equation_ne_zero_of_expected room.le fs ds pos hom dim a
    obtain ⟨gs, gh, count, cone, sing⟩ := eliminateLinearEquation fs ds hom a one nz
    have dimension : n+1-(r+1) = n-r := by omega
    obtain ⟨m,l,e,hs,mn,lr,lm,d,deg,N,D,S⟩ := ih n (by omega) gs (ds ∘ a.succAbove) (fun i ↦ pos _) gh
      (cone.trans (dim.trans (congrArg _ dimension)))
    exact ⟨m,l,e.trans ⟨_,Fin.succAbove_right_injective⟩,hs, by omega, by omega, lm, d.trans dimension.symm,
      deg,N.trans count,D, fun t h ↦ S t (sing t h)⟩

end DimensionGrowth.Marmon
