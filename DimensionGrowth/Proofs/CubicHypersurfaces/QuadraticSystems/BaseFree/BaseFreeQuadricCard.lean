/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.DegreeGrid
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! A set-theoretic Bézout bound for the actual geometric fibres. At each
positive-dimensional component one of the original equations is proper. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {t f n : ℕ}

/-- A finite projective intersection of quadrics contains at most `δ 2^d`
points on an integral component of dimension `d` and degree `δ`. Only the
common affine cone's dimension is needed. -/
theorem finiteQuadricIntersection_card (F : Fin f → Poly k n) (hom : ∀ i, (F i).IsHomogeneous 2)
    (small : affineDim {x : Vec k n | ∀ i, eval x (F i)=0} ≤ 1)
    {d δ : ℕ} (I : Ideal (Poly k n)) (projective : IsProjectiveIdeal I) (degree : DimDegree I d δ)
    (T : Finset (Point k n)) (on : ∀ p∈T, p∈idealPoints I) (cut : ∀ p∈T, ∀ i, eval p.rep (F i)=0) :
    T.card ≤ δ*2^d := by
  classical
  induction d generalizing δ I T with
  | zero =>
    obtain ⟨finite,bd⟩ := zeroDimensional_pointCount I degree
    simpa only [pow_zero,mul_one,Set.ncard_coe_finset] using
      (Set.ncard_le_ncard (show (T : Set _) ⊆ idealPoints I from on) finite).trans bd
  | succ d ih =>
    obtain ⟨i,proper⟩ : ∃ i, F i ∉ I := by
      by_contra! all
      have inc : zeroLocus k I ⊆ {x | ∀ i, eval x (F i)=0} := fun x hx j ↦ hx _ (all j)
      let _ : I.IsPrime := projective.2.1
      have low := (affineDim_mono inc).trans small
      rw [affineDim,IsPrime.vanishingIdeal_zeroLocus,coneDimension_of_dimDegree I projective degree] at low
      have bad : d+1+1≤1 := by exact_mod_cast low
      omega
    obtain ⟨pieces,budget,props,cover⟩ := properSection_components I projective degree (hom i) proper (by decide)
    let part (b : Ideal (Poly k n) × ℕ × ℕ) := T.filter fun p ↦ p∈idealPoints b.1
    let cost (b : Ideal (Poly k n) × ℕ × ℕ) := b.2.2*2^d
    have count := cardinal_le_cover_sum T pieces part cost (by
      intro p hp
      have both := (mem_zeroLocus_principalSection I (F i) p.rep).mpr ⟨on p hp,cut p hp i⟩
      obtain ⟨b,mem,here⟩ := (cover p.rep p.rep_ne_zero).mp both
      exact ⟨b,mem,Finset.mem_filter.mpr ⟨hp,here⟩⟩) (by
      intro b hb
      obtain ⟨_,pr,eq,_,deg⟩ := props b hb
      apply ih b.1 pr (Nat.succ.inj eq ▸ deg) (part b)
      · exact fun _ h ↦ (Finset.mem_filter.mp h).2
      · exact fun p h ↦ cut p (Finset.mem_filter.mp h).1)
    have sum : (pieces.map cost).sum=(pieces.map fun b ↦ b.2.2).sum*2^d := by
      clear count budget props cover
      induction pieces with
      | nil => simp
      | cons b l rec => simp only [List.map_cons,List.sum_cons,cost,add_mul]; exact congrArg (_+·) rec
    rw [sum] at count
    exact count.trans ((Nat.mul_le_mul_right _ budget).trans_eq (by ring))

namespace NormalForms

private def levelConeForms (M : NormalForms k t f) (y : Vec k f) (i : Fin f) : Poly k (t+1) :=
  rename Fin.succ (M.outputs i) - C (y i)*X 0^2

omit [IsAlgClosed k] in
private theorem levelCone_value (M : NormalForms k t f) (y : Vec k f) (x : Vec k (t+1)) :
    (∀ i, eval x (levelConeForms M y i)=0) ↔ M.mapValue (Fin.tail x)= x 0^2 • y := by
  rw [funext_iff]
  simp only [levelConeForms,map_sub,eval_rename,map_mul,eval_C,map_pow,eval_X,sub_eq_zero]
  exact forall_congr' fun i ↦ by
    change (eval (x ∘ Fin.succ) (M.outputs i) = y i * x 0^2) ↔
      eval (x ∘ Fin.succ) (M.outputs i) = x 0^2 * y i
    rw [mul_comm (y i)]

private theorem levelCone_dimension (M : NormalForms k t f) (free : M.base=∅) (y : Vec k f) :
    affineDim {x | ∀ i, eval x (levelConeForms M y i)=0} ≤ 1 := by
  let C := {x | ∀ i, eval x (levelConeForms M y i)=0}
  let R : Set (Vec k (t+1)) := insert 0 (Fin.cons (α:=fun _ ↦ k) 1 '' M.fiber y)
  have finite : R.Finite := ((M.baseFree_fibre_finite free y).image _).insert _
  let g (i : Fin (t+1)) : Poly k ((t+1)+1) := X ((0:Fin 1).natAdd (t+1))*X (i.castAdd 1)
  have inside : C ⊆ parametrizedImage R g := by
    intro x hx
    have level := (levelCone_value M y x).mp hx
    suffices line : ∃ v∈R, ∃ a : k, a • v=x by
      obtain ⟨v,hv,a,eq⟩ := line
      exact ⟨v,hv,fun _ ↦ a,funext fun i ↦ by simpa [g] using congrFun eq i⟩
    by_cases zero : x 0=0
    · have z := (M.baseFree_zeroFibre free ▸ (show Fin.tail x∈M.fiber 0 from by
          change M.mapValue (Fin.tail x) = 0
          simpa [zero] using level) : Fin.tail x∈({0} : Set (Vec k t)))
      exact ⟨0,Set.mem_insert ..,0,(zero_smul ..).trans (funext (Fin.cases zero.symm (fun j ↦ (congrFun (show Fin.tail x=0 from z) j).symm)))⟩
    let u := (x 0)⁻¹ • Fin.tail x
    have lev : u∈M.fiber y := by
      change M.mapValue ((x 0)⁻¹ • Fin.tail x) = y
      rw [M.quadraticValue_scale,level,smul_smul,←mul_pow,inv_mul_cancel₀ zero,one_pow,one_smul]
    refine ⟨Fin.cons 1 u,Set.mem_insert_of_mem _ ⟨u,lev,rfl⟩,x 0,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ j =>
      change (x 0 • (x 0)⁻¹ • Fin.tail x) j = Fin.tail x j
      exact congrFun (smul_inv_smul₀ zero (Fin.tail x)) j
  exact (affineDim_mono inside).trans ((parametrizedImage_dimension R g).trans (by
    simpa using add_le_add_left (affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)) 1))

set_option maxHeartbeats 550000 in
/-- For `t` normal variables, every geometric fibre has at most `2^t`
distinct points, uniformly in its level, the field and the quadrics. -/
theorem baseFree_fibre_card (M : NormalForms k t f) (free : M.base=∅) (y : Vec k f) :
    (M.fiber y).ncard ≤ 2^t := by
  classical
  let F := levelConeForms M y
  have hom i : (F i).IsHomogeneous 2 := (M.quadratic i).rename_isHomogeneous.sub ((isHomogeneous_X_pow (R:=k) 0 2).C_mul _)
  have finite := M.baseFree_fibre_finite free y
  let z (u : Vec k t) : Vec k (t+1) := Fin.cons 1 u
  have nz u : z u≠0 := fun h ↦ (one_ne_zero : (1:k)≠0) (by simpa [z] using congrFun h 0)
  let p (u : Vec k t) := Projectivization.mk k (z u) (nz u)
  have inj : Function.Injective p := by
    intro u v h
    obtain ⟨s,eq⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp h
    have one : s=1 := by simpa [z,Pi.smul_apply] using congrFun eq 0
    exact funext fun j ↦ by simpa [z,one] using (congrFun eq j.succ).symm
  let T : Finset (Point k (t+1)) := finite.toFinset.map ⟨p,inj⟩
  let U : Submodule k (Vec k (t+1)) := ⊤
  have rank : finrank k U=t+1 := (finrank_top ..).trans (finrank_fin_fun k)
  let I := vanishingIdeal k (U : Set (Vec k (t+1)))
  have on (q : Point k (t+1)) (_ : q∈T) : q∈idealPoints I :=
    zeroLocus_vanishingIdeal_le (U : Set (Vec k (t+1))) (show q.rep∈U from Submodule.mem_top)
  have van (q : Point k (t+1)) (hq : q∈T) (i : Fin f) : eval q.rep (F i)=0 := by
    obtain ⟨u,hu,huq⟩ := Finset.mem_map.mp hq
    change p u=q at huq
    subst q
    obtain ⟨s,hs⟩ := Projectivization.exists_smul_eq_mk_rep k (z u) (nz u)
    have rep : (s:k) • z u = (p u).rep := hs
    have val : M.mapValue u=y := finite.mem_toFinset.mp hu
    have inCone := (levelCone_value M y (z u)).mpr (by simpa [z] using val)
    rw [←rep,(hom i).eval_smul,show eval (z u) (F i)=0 from inCone i,mul_zero]
  have count := finiteQuadricIntersection_card (n:=t+1) (f:=f) (d:=t) (δ:=1) F hom
    (M.levelCone_dimension free y) I (subspaceIdeal_dimension U rank).1
    (subspaceIdeal_degreeOne U rank) T on van
  rw [Set.ncard_eq_toFinset_card _ finite]
  simpa only [T,Finset.card_map,one_mul] using count

end NormalForms
end DimensionGrowth
