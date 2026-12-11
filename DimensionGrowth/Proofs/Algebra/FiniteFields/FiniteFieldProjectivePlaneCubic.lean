/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldSingularPlaneCubic
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneBezout
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Finite-field plane-cubic counts including singularities on the original
line at infinity. A chart through a geometric singularity can be chosen by
permuting the original coordinates over the ground field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

/-- Only the intersection with the line at infinity is lost when counting
a plane curve on any one of its ground-field coordinate charts. -/
theorem finiteFieldPlaneCurve_chartCard {d : ℕ} (hd : 1 < d) (H : Poly k 3)
    (hom : H.IsHomogeneous d) (irr : Irreducible H) (e : Equiv.Perm (Fin 3)) :
    (hypersurface H).ncard ≤
      {x : Vec k 2 | eval x (firstChart (1:k) (rename e H)) = 0}.ncard + d := by
  classical
  let j := e.symm 0
  let a (z : Vec k 2) := Fin.cons (1:k) z ∘ e
  have nz (z) : a z ≠ 0 := by
    intro zero
    exact (one_ne_zero : (1:k) ≠ 0) (by simpa [a,j] using congrFun zero j)
  let pt (z) := Projectivization.mk k (a z) (nz z)
  let S := {z : Vec k 2 | eval z (firstChart (1:k) (rename e H)) = 0}
  let L := {p ∈ hypersurface H | p.rep j = 0}
  have cover : hypersurface H ⊆ pt '' S ∪ L := by
    intro p hp
    by_cases zero : p.rep j = 0
    · exact Or.inr ⟨hp,zero⟩
    let b := (p.rep j)⁻¹
    let w := b • (p.rep ∘ e.symm)
    have one : w 0 = 1 := inv_mul_cancel₀ zero
    have cons : Fin.cons 1 (Fin.tail w) = w := by rw [← one,Fin.cons_self_tail]
    have scale : w ∘ e = b • p.rep := funext fun i ↦ by simp [w,Function.comp_apply,Pi.smul_apply]
    refine Or.inl ⟨Fin.tail w,?_,?_⟩
    · change eval (Fin.tail w) (firstChart 1 (rename e H)) = 0
      rw [firstChart_eval,cons,eval_rename,scale,hom.eval_smul,show eval p.rep H=0 from hp,mul_zero]
    · change Projectivization.mk k (a (Fin.tail w)) _ = p
      rw [← p.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' k ..).mpr ⟨b,by dsimp only [a]; rw [cons,scale]⟩
  have proper : ¬ H ∣ X j := by
    intro dv
    have low := totalDegree_le_of_dvd_of_isDomain dv (X_ne_zero j)
    rw [hom.totalDegree irr.ne_zero,totalDegree_X] at low
    omega
  have boundary : L.ncard ≤ d := by
    rw [Set.ncard_eq_toFinset_card L]
    have mem (p : Point k 3) (hp : p ∈ (Set.toFinite L).toFinset) : p ∈ L :=
      (Set.Finite.mem_toFinset _).mp hp
    have bound := projectivePlaneIntersection_card hom irr (isHomogeneous_X k j) proper (Set.toFinite L).toFinset
      (fun p hp ↦ (mem p hp).1)
      (fun p hp ↦ (eval_X (f := p.rep) j).trans (mem p hp).2)
    simpa only [mul_one] using bound
  exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le ..).trans (Nat.add_le_add Set.ncard_image_le boundary))

/-- Every geometrically singular absolutely irreducible projective plane cubic
has at most `q+5` rational points, also when its singularity is at infinity
in the original affine chart. -/
theorem finiteField_singularProjectivePlaneCubic_card (H : Poly k 3) (form : geoForm 3 H)
    (sing : ∃ v ∈ singularCone (geometric H), v ≠ 0) :
    (hypersurface H).ncard ≤ Fintype.card k+5 := by
  classical
  obtain ⟨v,hv,nv⟩ := sing
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nv
  let e := Equiv.swap 0 j
  let G := rename e H
  let ι := algebraMap k (Alg k)
  have geo : geometric G = rename e (geometric H) := by simp only [G,geometric,map_rename]
  have hom : (geometric G).IsHomogeneous 3 := (IsHomogeneous.rename_isHomogeneous form.1).map ι
  have irr : Irreducible (geometric G) := by
    rw [geo]
    exact (MulEquiv.irreducible_iff (renameEquiv (Alg k) e)).mpr form.2
  let u := v ∘ e.symm
  have back : u ∘ e = v := funext fun i ↦ by simp [u]
  have hu : u ∈ singularCone (geometric G) := by
    rw [geo]
    refine ⟨by rw [eval_rename,back]; exact hv.1,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [pderiv_rename e.injective,eval_rename,back]
    exact hv.2 _
  have unit : u 0 ≠ 0 := by simpa [u,e] using nj
  let w := (u 0)⁻¹ • u
  have first : w 0 = 1 := inv_mul_cancel₀ unit
  have hw : w ∈ singularCone (geometric G) := by
    refine ⟨?_,fun i ↦ ?_⟩
    · change eval ((u 0)⁻¹ • u) (geometric G)=0
      rw [hom.eval_smul,hu.1,mul_zero]
    · change eval ((u 0)⁻¹ • u) (pderiv i (geometric G))=0
      rw [hom.pderiv.eval_smul,hu.2 i,mul_zero]
  let f := firstChart (1:k) G
  have chart : geometric f = firstChart 1 (geometric G) := by
    change MvPolynomial.map ι (firstChart 1 G) = _
    rw [firstChart_map,map_one]; rfl
  have full := firstChart_degree_of_irreducible hom irr (by decide : 2 ≤ 3)
  have degree : f.totalDegree = 3 := by
    have h : (geometric f).totalDegree = 3 := chart ▸ full
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using h
  have fi : Irreducible (geometric f) := chart ▸ firstChart_irreducible hom irr (by decide) full
  have fs : (singularCone (geometric f)).Nonempty := by
    rw [chart]
    exact ⟨Fin.tail w,firstChart_singular _ _ _ (by rwa [← first,Fin.cons_self_tail])⟩
  have affine := finiteField_singularPlaneCubic_card f degree fi fs
  exact (finiteFieldPlaneCurve_chartCard (by decide : 1 < 3) H form.1 form.irreducible e).trans
    (Nat.add_le_add_right affine 3)

/-- The original affine points embed into the rational points of their
projective closure, over the same finite field. -/
theorem finiteFieldPlaneCurve_card_le_closure (F : Poly k 2) (d : ℕ) (deg : F.totalDegree ≤ d) :
    {x : Vec k 2 | eval x F = 0}.ncard ≤ (hypersurface (homogenized F d)).ncard := by
  let a (x : Vec k 2) : Vec k 3 := Fin.cons (1:k) x
  have nz (x) : a x ≠ 0 := fun h ↦ (one_ne_zero : (1:k) ≠ 0) (by simpa [a] using congrFun h 0)
  let pt (x) := Projectivization.mk k (a x) (nz x)
  have inj : Function.Injective pt := by
    intro x y eq
    obtain ⟨s,scale⟩ := (Projectivization.mk_eq_mk_iff' k ..).mp eq
    have one : s = 1 := by simpa [a] using congrFun scale 0
    rw [one,one_smul] at scale
    exact funext fun i ↦ (congrFun scale i.succ).symm
  apply Set.ncard_le_ncard_of_injOn pt _ inj.injOn
  intro x hx
  obtain ⟨s,rep⟩ := Projectivization.exists_smul_eq_mk_rep k (a x) (nz x)
  change eval (Projectivization.mk k (a x) _).rep (homogenized F d) = 0
  rw [←rep,Units.smul_def,(homogenized_homogeneous ..).eval_smul,
    show eval (a x) (homogenized F d) = _ from homogenized_atOne F deg x,show eval x F = 0 from hx,mul_zero]

/-- The only plane cubics still required in the source estimate have
geometrically smooth projective closure. Both constants are uniform
in the field and the equation. -/
def finiteFieldSmoothProjectivePlaneCubicCount : Prop :=
  ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
    ∀ F : Poly k 2, F.totalDegree = 3 → Irreducible (geometric F) →
      (∀ v ∈ singularCone (geometric (homogenized F 3)), v = 0) →
      let q : ℝ := Fintype.card k
      CardBound {x : Vec k 2 | eval x F = 0} (q+C*q^(1/2:ℝ))

/-- Singularities anywhere on the projective closure contribute at most
`q+5` affine points. The smooth projective input implies all of the
degree-three, dimension-one source bound. -/
theorem finiteFieldPlaneCubic_source_of_projectivelySmooth (smooth : finiteFieldSmoothProjectivePlaneCubicCount) :
    ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
      ∀ F : Poly k (1+1), F.totalDegree = 3 → Irreducible (geometric F) →
        let q : ℝ := Fintype.card k
        CardBound {x : Vec k (1+1) | eval x F = 0} (q^(1:ℕ)+C*q^((1:ℝ)-1/2)) := by
  obtain ⟨C,q₀,_,threshold,regular⟩ := smooth
  let D := max 5 C
  have five : 5 ≤ D := le_max_left ..
  refine ⟨D,q₀,by linarith,threshold,?_⟩
  intro k _ _ large F deg irr q
  rw [pow_one,show (1:ℝ)-1/2 = 1/2 by norm_num]
  let H := homogenized F 3
  by_cases sing : ∃ v ∈ singularCone (geometric H), v ≠ 0
  · have gd : (geometric F).totalDegree = 3 := by
      simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg
    have form : geoForm 3 H := ⟨homogenized_homogeneous ..,by
      change Irreducible (MvPolynomial.map _ (homogenized F 3))
      rw [homogenized_map,← gd]
      exact homogenized_irreducible irr⟩
    have pts : ({x : Vec k 2 | eval x F = 0}.ncard : ℝ) ≤ q+5 := by
      dsimp only [q]
      exact_mod_cast (finiteFieldPlaneCurve_card_le_closure F 3 deg.le).trans
        (finiteField_singularProjectivePlaneCubic_card H form sing)
    have unit : 1 ≤ q^(1/2:ℝ) := Real.one_le_rpow (threshold.trans large) (by norm_num)
    exact ⟨Set.toFinite _,pts.trans (by linarith [mul_le_mul_of_nonneg_left unit (by linarith : 0 ≤ D)])⟩
  · push Not at sing
    exact (regular k large F deg irr sing).weaken
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (by positivity) _)))

end DimensionGrowth
