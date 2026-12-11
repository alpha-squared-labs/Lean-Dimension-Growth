/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldContainedSpaces
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Planes through a point of a cubic fourfold whose tangent
hyperplane contains no three-space on the cubic. In this situation
the tangent section is integral. Its quadratic polar bounds the number
of planes through the point whenever the second fundamental form is
nonzero. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

theorem eval_polar_eq_dot_gradient (F : Poly k n) (w x : Vec k n) :
    eval x (polar F w) = dot w (gradientAt F x) := by
  simp [polar, gradientAt, dot, smul_eq_C_mul]

/-- A reducible homogeneous cubic in n+1 coordinates contains a
hyperplane defined over its factorization field. This includes the
zero restriction. -/
theorem reducibleCubic_contains_hyperplane [Infinite k] {F : Poly k (n+1)} (hom : F.IsHomogeneous 3)
    (red : ¬ Irreducible F) : ∃ U : Submodule k (Vec k (n+1)),
      finrank k U = n ∧ ∀ x ∈ U, eval x F = 0 := by
  obtain ⟨L, Q, lin, nz, eq⟩ : ∃ L Q : Poly k (n+1), L.IsHomogeneous 1 ∧ L ≠ 0 ∧ F = L*Q := by
    by_cases z : F = 0
    · exact ⟨X (Fin.last n), 0, isHomogeneous_X .., X_ne_zero _, by simp [z]⟩
    obtain ⟨L, Q, lin, _, nz, eq⟩ := linearQuadricProduct hom z red
    exact ⟨L, Q, lin, nz, eq⟩
  obtain ⟨a, rfl⟩ := homogeneous_one lin
  let f := dotProductEquiv k (Fin (n+1)) a
  have ev (x : Vec k (n+1)) : eval x (linForm a) = f x := by
    change eval x (linForm a) = ∑ i, a i * x i
    simp [linForm]
  have nf : f ≠ 0 := fun h ↦ nz (MvPolynomial.funext fun x ↦ by rw [ev, h]; simp)
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  rw [finrank_fin_fun] at rank
  refine ⟨LinearMap.ker f, Nat.succ.inj rank, ?_⟩
  intro x hx
  rw [eq, map_mul, ev, LinearMap.mem_ker.mp hx, zero_mul]

def fourfoldPlanesThrough (F : Poly k 6) (x : Vec k 6) : Set (Submodule k (Vec k 6)) :=
  {W | finrank k W = 3 ∧ x ∈ W ∧ ∀ v ∈ W, eval v F = 0}

def cubicCodimThreeThrough {d : ℕ} (F : Poly k (d+4)) (x : Vec k (d+4)) :=
  {W : Submodule k (Vec k (d+4)) | finrank k W = d+1 ∧ x ∈ W ∧ ∀ y ∈ W, eval y F = 0}

def cubicDirectionCone (F : Poly k n) (x : Vec k n) : Set (Vec k n) :=
  {y | dot y (gradientAt F x) = 0 ∧ eval y F = 0 ∧ eval y (polar F x) = 0}

theorem containedSpace_subset_directionCone [Infinite k] {F : Poly k n} {W : Submodule k (Vec k n)}
    (van : ∀ y ∈ W, eval y F = 0) {x : Vec k n} (hx : x ∈ W) : (W : Set _) ⊆ cubicDirectionCone F x :=
  fun y hy ↦ ⟨(eval_polar_eq_dot_gradient ..).symm.trans (polar_vanishes_on_subspace van hy x hx),
    van y hy,polar_vanishes_on_subspace van hx y hy⟩

/-- At a smooth nonflat point, if its tangent hyperplane contains
no ambient codimension-two linear space on the cubic, at most six
contained codimension-three spaces pass through the point. -/
theorem tangentCubic_directionGeometry [Infinite k] {d : ℕ} {F : Poly k (d+4)} (hom : F.IsHomogeneous 3)
    (x : Vec k (d+4)) (onF : eval x F = 0) (smooth : gradientAt F x ≠ 0)
    (nonflat : ∃ v, dot v (gradientAt F x) = 0 ∧ eval v (polar F x) ≠ 0)
    (avoid : ∀ U ∈ {U : Submodule k (Vec k (d+4)) | finrank k U = d+2 ∧ ∀ y ∈ U, eval y F = 0}, ∃ v ∈ U, dot v (gradientAt F x) ≠ 0) :
    ((cubicCodimThreeThrough F x).Finite ∧ (cubicCodimThreeThrough F x).ncard ≤ 6) ∧
      dimAtMost (cubicDirectionCone F x) (d+1:ℕ) := by
  let g := gradientAt F x
  let T := LinearMap.ker (dotProductEquiv k (Fin (d+4)) g)
  have inT (v : Vec k (d+4)) : v ∈ T ↔ dot v g = 0 := by
    change g ⬝ᵥ v = 0 ↔ v ⬝ᵥ g = 0
    rw [dotProduct_comm]
  have rk := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr smooth)
  rw [finrank_fin_fun] at rk
  have tangentRank : finrank k T = d+3 := by change finrank k T + 1 = d+4 at rk; omega
  let E := ((finBasis k T).reindex (finCongr tangentRank)).equivFun.symm
  let J := T.subtype.comp E.toLinearMap
  have inj : Function.Injective J := T.subtype_injective.comp E.injective
  have imageJ : LinearMap.range J = T := by
    rw [show J = T.subtype.comp E.toLinearMap from rfl, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr E.surjective), Submodule.range_subtype]
  let G := linearPullback J F
  have cubic := homogeneous_linearPullback J hom
  have irr : Irreducible G := by
    by_contra red
    obtain ⟨W, dim, van⟩ := reducibleCubic_contains_hyperplane (n := d+2) cubic red
    have member : W.map J ∈ {U : Submodule k (Vec k (d+4)) | finrank k U = d+2 ∧ ∀ y ∈ U, eval y F = 0} := by
      refine ⟨(Submodule.equivMapOfInjective J inj W).finrank_eq.symm.trans dim, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact (eval_linearPullback J v F).symm.trans (van v hv)
    obtain ⟨v, ⟨t, _, rfl⟩, nt⟩ := avoid _ member
    exact nt ((inT _).mp (imageJ.le (LinearMap.mem_range_self J t)))
  have xt : x ∈ T := (inT _).mpr (by
    have e := congrArg (eval x) hom.sum_X_mul_pderiv
    simpa only [map_sum, map_mul, eval_X, map_nsmul, onF, nsmul_zero, dot, g, gradientAt] using e)
  obtain ⟨u, ju⟩ := (show x ∈ LinearMap.range J from imageJ.ge xt)
  have nw : polar G u ≠ 0 := by
    intro zero
    obtain ⟨v, hv, nzero⟩ := nonflat
    obtain ⟨t, rfl⟩ := (show v ∈ LinearMap.range J from imageJ.ge ((inT _).mpr hv))
    apply nzero
    rw [← ju, ← eval_linearPullback, ← polar_linearPullback, show polar (linearPullback J F) u = 0 from zero, map_zero]
  let A := {W : Submodule k (Vec k (d+3)) | finrank k W = d+1 ∧ u ∈ W ∧ ∀ y ∈ W, eval y G = 0}
  obtain ⟨finite, count⟩ := cubicLinearSpaces_through_nonvertex (d := d) cubic irr u nw
  let push (W : Submodule k (Vec k (d+3))) := W.map J
  have sub : cubicCodimThreeThrough F x ⊆ push '' A := by
    rintro W ⟨rank, mem, van⟩
    have le : W ≤ LinearMap.range J := fun w hw ↦ imageJ.ge ((inT w).mpr
      ((eval_polar_eq_dot_gradient F w x).symm.trans (polar_vanishes_on_subspace van hw x mem)))
    have eq : (W.comap J).map J = W := Submodule.map_comap_eq_of_le le
    have dim := (Submodule.equivMapOfInjective J inj (W.comap J)).finrank_eq
    refine ⟨W.comap J, ⟨dim.trans ((congrArg (fun U : Submodule k (Vec k (d+4)) ↦ finrank k U) eq).trans rank),
      show J u ∈ W from ju.symm ▸ mem, fun y hy ↦ (eval_linearPullback J y F).trans (van _ hy)⟩, eq⟩
  have fin := finite.image push
  refine ⟨⟨fin.subset sub, ((Set.ncard_le_ncard sub fin).trans (Set.ncard_image_le finite)).trans count⟩,?_⟩
  let S := cubicDirectionCone F x
  let Z := {v : Vec k (d+3) | eval v G = 0 ∧ eval v (polar G u) = 0}
  have proper : ¬G ∣ polar G u := by
    intro dvd
    have le := totalDegree_le_of_dvd_of_isDomain dvd nw
    rw [cubic.totalDegree irr.ne_zero,(cubicPolar_homogeneous cubic u).totalDegree nw] at le
    omega
  obtain ⟨L,leftInv⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have back (v : Vec k (d+4)) (hv : v ∈ S) : J (L v) = v := by
    obtain ⟨w,rfl⟩ := (show v ∈ LinearMap.range J from imageJ.ge ((inT _).mpr hv.1))
    exact congrArg J (DFunLike.congr_fun leftInv w)
  have transfer : affineDim S ≤ affineDim Z := linearImage_dimension_le Z S L J (fun v hv ↦ by
    refine ⟨?_,?_⟩
    · rw [show G = linearPullback J F from rfl,eval_linearPullback,back v hv]
      exact hv.2.1
    rw [show G = linearPullback J F from rfl,polar_linearPullback,eval_linearPullback,ju,back v hv]
    exact hv.2.2) back
  apply dimAtMost_of_affineDim_le S (transfer.trans (affineDim_le_of_dimAtMost (d := d+1) ?_))
  rcases Z.eq_empty_or_nonempty with empty | ne
  · exact Or.inl empty
  obtain ⟨q,eq,le⟩ := properIntersection_dimension G (polar G u) irr proper Z ne (fun _ h ↦ h.1) (fun _ h ↦ h.2)
  exact Or.inr ⟨q,eq,by omega⟩

theorem tangentCubic_codimThree_count [Infinite k] {d : ℕ} {F : Poly k (d+4)} (hom : F.IsHomogeneous 3)
    (x : Vec k (d+4)) (onF : eval x F = 0) (smooth : gradientAt F x ≠ 0)
    (nonflat : ∃ v, dot v (gradientAt F x) = 0 ∧ eval v (polar F x) ≠ 0)
    (avoid : ∀ U ∈ {U : Submodule k (Vec k (d+4)) | finrank k U = d+2 ∧ ∀ y ∈ U, eval y F = 0}, ∃ v ∈ U, dot v (gradientAt F x) ≠ 0) :
    (cubicCodimThreeThrough F x).Finite ∧ (cubicCodimThreeThrough F x).ncard ≤ 6 :=
  (tangentCubic_directionGeometry hom x onF smooth nonflat avoid).1


theorem tangentCubic_planes_count [Infinite k] {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (x : Vec k 6) (onF : eval x F = 0) (smooth : gradientAt F x ≠ 0)
    (nonflat : ∃ v, dot v (gradientAt F x) = 0 ∧ eval v (polar F x) ≠ 0)
    (avoid : ∀ U ∈ fourfoldThreeSpaces F, ∃ v ∈ U, dot v (gradientAt F x) ≠ 0) :
    (fourfoldPlanesThrough F x).Finite ∧ (fourfoldPlanesThrough F x).ncard ≤ 6 :=
  tangentCubic_codimThree_count (d := 2) hom x onF smooth nonflat avoid

end DimensionGrowth
