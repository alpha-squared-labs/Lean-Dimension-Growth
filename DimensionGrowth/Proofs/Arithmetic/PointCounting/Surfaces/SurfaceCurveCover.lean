/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.ProjectiveCurveInput
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.LinearSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Data.Set.Card.Arithmetic

/-! The auxiliary curves on proper cubic surface sections. Components
are integral over K, as required by the published uniform curve bound.
Keeping their total degree controls the sum for arbitrarily large degrees. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

structure SurfaceCurveCover {K : Type} [Field K] [NumberField K] (F : Poly K 4) (T : ℝ) where
  size : ℕ
  curve : Fin size → Ideal (Poly K 4)
  degree : Fin size → ℕ
  prime : ∀ i, IsProjectiveIdeal (curve i)
  positive : ∀ i, 0 < degree i
  dimDegree : ∀ i, DimDegree (curve i) 1 (degree i)
  containsForm : ∀ i, F ∈ curve i
  covers : ∀ q ∈ atHeight (hypersurface F) T, ∃ i, q ∈ idealPoints (curve i)

theorem SurfaceCurveCover.size_le_degreeSum {K : Type} [Field K] [NumberField K]
    {F : Poly K 4} {T : ℝ} (Z : SurfaceCurveCover F T) : (Z.size:ℝ) ≤ ∑ i, (Z.degree i : ℝ) := by
  calc
    _ = ∑ _ : Fin Z.size, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast Z.positive i

/-- A proper degree-m cut of a surface of degree d is covered by K-integral
curves of total degree at most dm. The conclusion applies to every
nonzero representative, including the normalized original affine chart. -/
theorem surfaceSection_curveFamily {K : Type} [Field K] {F G : Poly K 4} {d m : ℕ}
    (hf : geoForm d F) (positive : 2≤d) (hom : G.IsHomogeneous m) (proper : ¬ F ∣ G) :
    ∃ (r : ℕ) (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ),
      (∑ i, δ i) ≤ m*d ∧ (∀ i, IsProjectiveIdeal (I i)) ∧ (∀ i, 0 < δ i) ∧
      (∀ i, DimDegree (I i) 1 (δ i)) ∧ (∀ i, F ∈ I i) ∧
      ∀ x : Vec K 4, x ≠ 0 → eval x F = 0 → eval x G = 0 → ∃ i, x ∈ zeroLocus K (I i) := by
  classical
  by_cases pos : 0 < m
  · let P := Ideal.span {F}
    have hp := projectiveIdeal_of_irreducibleForm hf.1 hf.irreducible positive
    have degree := hypersurface_dimDegree (d := 2) hf.1 hf.irreducible.ne_zero (by omega : 0<d)
    obtain ⟨l,budget,props,cover⟩ := properSection_components P hp degree hom
      (fun h ↦ proper (Ideal.mem_span_singleton.mp h)) pos
    refine ⟨l.length,fun i ↦ (l.get i).1,fun i ↦ (l.get i).2.2,?_,
      fun i ↦ (props _ (l.get_mem i)).2.1,fun i ↦ (props _ (l.get_mem i)).2.2.2.1,?_,?_,?_⟩
    · have eq : (∑ i, (l.get i).2.2) = (l.map (fun t ↦ t.2.2)).sum := by
        rw [← List.sum_ofFn]
        conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
        rfl
      exact eq ▸ budget
    · intro i
      have dim := (props _ (l.get_mem i)).2.2.1
      exact (show (l.get i).2.1 = 1 by omega) ▸ (props _ (l.get_mem i)).2.2.2.2
    · intro i
      exact (props _ (l.get_mem i)).1.le ((le_sup_left : P ≤ P ⊔ Ideal.span {G}) (Ideal.mem_span_singleton_self F))
    · intro x nx fx gx
      have mem : x ∈ zeroLocus K P := by
        intro g hg
        obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hg
        change eval x (F*v) = 0
        rw [map_mul,fx,zero_mul]
      obtain ⟨t,ht,van⟩ := (cover x nx).mp ((mem_zeroLocus_principalSection P G x).mpr ⟨mem,gx⟩)
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
      exact ⟨i,van⟩
  · have zero : G.totalDegree = 0 := Nat.le_zero.mp (by simpa only [show m = 0 by omega] using hom.totalDegree_le)
    have constant := totalDegree_eq_zero_iff_eq_C.mp zero
    refine ⟨0,Fin.elim0,Fin.elim0,by simp,fun i ↦ i.elim0,fun i ↦ i.elim0,
      fun i ↦ i.elim0,fun i ↦ i.elim0,?_⟩
    intro x _ _ gx
    rw [constant,eval_C] at gx
    exact (proper (by rw [constant,gx,map_zero]; exact dvd_zero _)).elim

theorem cubicSection_curveFamily {K : Type} [Field K] {F G : Poly K 4} {m : ℕ}
    (hf : geoForm 3 F) (hom : G.IsHomogeneous m) (proper : ¬ F ∣ G) :
    ∃ (r : ℕ) (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ),
      (∑ i, δ i) ≤ m*3 ∧ (∀ i, IsProjectiveIdeal (I i)) ∧ (∀ i, 0 < δ i) ∧
      (∀ i, DimDegree (I i) 1 (δ i)) ∧ (∀ i, F ∈ I i) ∧
      ∀ x : Vec K 4, x ≠ 0 → eval x F = 0 → eval x G = 0 → ∃ i, x ∈ zeroLocus K (I i) :=
  surfaceSection_curveFamily hf (by decide) hom proper

/-- The projective covering estimate gives a cover with degree sum O(T^α) for every fixed α >
√3/2. -/
theorem cubicSurface_curveCover_exponent (aux : Claim.surfaceAndConicCovers) (K : Type) [Field K] [NumberField K]
    (α : ℝ) (hα : Real.sqrt 3 / 2 < α) :
    ∃ M : ℝ, 0 < M ∧ ∀ (F : Poly K 4), geoForm 3 F → ∀ T : ℝ, 2 ≤ T →
      ∃ Z : SurfaceCurveCover F T, (∑ i, (Z.degree i : ℝ)) ≤ M*T^α := by
  let η := α-Real.sqrt 3/2
  have hη : 0 < η := sub_pos.mpr hα
  obtain ⟨a, ha⟩ := aux K η hη
  let A := max 1 a
  have hA : 1 ≤ A := le_max_left ..
  refine ⟨6*A, by positivity, ?_⟩
  intro F hf T hT
  have unit : 1 ≤ T := by linarith
  have pt := zero_lt_one.trans_le unit
  obtain ⟨m, G, bound, hom, proper, cover⟩ := (ha T hT).1 F hf
  have hh : 1 ≤ coeffHeight F := Height.one_le_mulHeight _
  have saving := Real.rpow_le_one_of_one_le_of_nonpos hh
    (show -1/(6*Real.sqrt 3) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have term : 1+T^(Real.sqrt 3/2)*coeffHeight F^(-1/(6*Real.sqrt 3)) ≤ 2*T^(Real.sqrt 3/2) := by
    have le := mul_le_mul_of_nonneg_left saving (Real.rpow_nonneg pt.le (Real.sqrt 3/2))
    linarith [Real.one_le_rpow unit (by positivity : 0 ≤ Real.sqrt 3/2)]
  have degreeBound : (m:ℝ) ≤ (2*A)*T^α := bound.trans (calc
    _ ≤ (A*T^η)*(1+T^(Real.sqrt 3/2)*coeffHeight F^(-1/(6*Real.sqrt 3))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity)
    _ ≤ (A*T^η)*(2*T^(Real.sqrt 3/2)) := mul_le_mul_of_nonneg_left term (by positivity)
    _ = (2*A)*(T^η*T^(Real.sqrt 3/2)) := by ring
    _ = _ := by rw [← Real.rpow_add pt, sub_add_cancel])
  obtain ⟨r,I,δ,budget,prime,positive,dimDegree,contains,points⟩ := cubicSection_curveFamily hf hom proper
  let Z : SurfaceCurveCover F T := ⟨r,I,δ,prime,positive,dimDegree,contains,
    fun q hq ↦ points q.rep q.rep_ne_zero hq.1 (cover hq)⟩
  refine ⟨Z,?_⟩
  calc
    (∑ i, (δ i:ℝ)) ≤ (m:ℝ)*3 := by exact_mod_cast budget
    _ ≤ _ := (mul_le_mul_of_nonneg_right degreeBound (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

/-- The fixed cover exponent used for the sharp cubic surface bound. -/
theorem cubicSurface_curveCover (aux : Claim.surfaceAndConicCovers) (K : Type) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 < M ∧ ∀ (F : Poly K 4), geoForm 3 F → ∀ T : ℝ, 2 ≤ T →
      ∃ Z : SurfaceCurveCover F T, (∑ i, (Z.degree i : ℝ)) ≤ M*T^(7/8:ℝ) := by
  apply cubicSurface_curveCover_exponent aux K
  have bound := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 7/4)).mpr (by norm_num : (3:ℝ) < (7/4:ℝ)^2)
  linarith

/-- The total contribution from the components of degree at least three,
using BCK on the K-prime components themselves. The threshold 128 keeps
the bound uniform in the degrees up to the full auxiliary degree. -/
theorem surfaceCurveCover_highDegrees_of_curves (curveBounds : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K]
    (M : ℝ) (hM : 0 < M) : ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K 4) (T : ℝ), 2 ≤ T →
      ∀ Z : SurfaceCurveCover F T, (∑ i, (Z.degree i : ℝ)) ≤ M*T^(7/8:ℝ) →
      CardBound (atHeight {q : Point K 4 | ∃ i, 3 ≤ Z.degree i ∧ q ∈ idealPoints (Z.curve i)} T)
        (C*T^(16/9:ℝ)) := by
  classical
  obtain ⟨a,ha,curves⟩ := curveBounds K 3 (by decide)
  obtain ⟨L, hL, logs⟩ := logPower_height_bound 12 (by norm_num : (0:ℝ) < 1/256)
  let A := a*L*(128+M)
  have pA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*M, mul_pos pA hM, ?_⟩
  intro F T hT Z budget
  have unit : 1 ≤ T := by linarith
  have pt := zero_lt_one.trans_le unit
  let members (i : Fin Z.size) := atHeight {q ∈ idealPoints (Z.curve i) | 3 ≤ Z.degree i} T
  have per (i) : CardBound (members i) ((A*T^(9/10:ℝ))*(Z.degree i)) := by
    let δ : ℝ := Z.degree i
    by_cases hd : 3 ≤ Z.degree i
    · have three : (3:ℝ) ≤ δ := by dsimp [δ]; exact_mod_cast hd
      have pδ : 0 < δ := by linarith
      have base := (curves (Z.curve i) (Z.degree i) T (Z.prime i) (Z.dimDegree i) hT) (by omega)
      have logBound := logs T hT
      have reduced : CardBound (members i) (a*L*δ*(δ*T^(2/δ+1/256))) := by
        refine (base.subset (show members i ⊆ atHeight (idealPoints (Z.curve i)) T from
          fun _ h ↦ ⟨h.1.1,h.2⟩)).weaken ?_
        calc
          _ ≤ a*δ^2*T^(2/δ)*(L*T^(1/256:ℝ)) := mul_le_mul_of_nonneg_left logBound (by positivity)
          _ = _ := by rw [Real.rpow_add pt]; ring
      have exponent : δ*T^(2/δ+1/256) ≤ (128+M)*T^(9/10:ℝ) := by
        by_cases big : 128 ≤ δ
        · have den : 2/δ ≤ 1/64 := (div_le_iff₀ pδ).mpr (by linarith)
          have d := (Finset.single_le_sum (fun t _ ↦ Nat.cast_nonneg (Z.degree t)) (Finset.mem_univ i)).trans budget
          calc
            _ ≤ (M*T^(7/8:ℝ))*T^(1/64+1/256:ℝ) := mul_le_mul d
              (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) (by positivity) (by positivity)
            _ = M*T^(7/8+(1/64+1/256):ℝ) := by rw [Real.rpow_add pt (7/8)]; ring
            _ ≤ _ := mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le unit (by norm_num))
              (by positivity) (by positivity)
        · have den : 2/δ ≤ 2/3 := (div_le_iff₀ pδ).mpr (by linarith)
          exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) (by positivity) (by positivity)
      exact reduced.weaken ((mul_le_mul_of_nonneg_left exponent (by positivity : 0 ≤ a*L*δ)).trans_eq
        (by change _ = (A*T^(9/10:ℝ))*δ; dsimp [A]; ring))
    · have empty : members i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h ↦ hd h.1.2)
      rw [empty]; exact ⟨Set.finite_empty, by simp; positivity⟩
  let S := atHeight {q : Point K 4 | ∃ i, 3 ≤ Z.degree i ∧ q ∈ idealPoints (Z.curve i)} T
  have sub : S ⊆ ⋃ i, members i := by
    rintro q ⟨⟨i,hd,hq⟩,ht⟩; exact Set.mem_iUnion.mpr ⟨i,⟨hq,hd⟩,ht⟩
  have finite := Set.finite_iUnion (fun i ↦ (per i).1)
  refine ⟨finite.subset sub, ?_⟩
  calc
    (S.ncard:ℝ) ≤ ∑ i, ((members i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub finite).trans (Set.ncard_iUnion_le_of_fintype members)
    _ ≤ ∑ i, (A*T^(9/10:ℝ))*(Z.degree i) := Finset.sum_le_sum fun i _ ↦ (per i).2
    _ ≤ (A*T^(9/10:ℝ))*(M*T^(7/8:ℝ)) := by rw [← Finset.mul_sum]; gcongr
    _ = (A*M)*T^(9/10+7/8:ℝ) := by rw [Real.rpow_add pt]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by norm_num)) (by positivity)

theorem surfaceCurveCover_highDegrees (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (M : ℝ) (hM : 0 < M) : ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K 4) (T : ℝ), 2 ≤ T →
      ∀ Z : SurfaceCurveCover F T, (∑ i, (Z.degree i : ℝ)) ≤ M*T^(7/8:ℝ) →
      CardBound (atHeight {q : Point K 4 | ∃ i, 3 ≤ Z.degree i ∧ q ∈ idealPoints (Z.curve i)} T)
        (C*T^(16/9:ℝ)) :=
  surfaceCurveCover_highDegrees_of_curves (projectiveCurvePointBounds_of_published pub) K M hM

end DimensionGrowth
