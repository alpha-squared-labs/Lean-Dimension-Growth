/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryBaseLineMixedRanks
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryImageEquation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! An essential system of four quadrics through a line whose image
is a nonlinear surface has a quadratic relation. The image of each
binary fibre is controlled by the two mixed columns. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem zero_of_nonzero_open [Infinite k] {n : ℕ} {P Q : Poly k n} (nz : P≠0)
    (van : ∀ z,eval z P≠0 → eval z Q=0) : Q=0 := by
  have prod : P*Q=0 := MvPolynomial.funext fun z ↦ by
    rw [map_mul,map_zero]
    by_cases zero : eval z P=0
    · rw [zero,zero_mul]
    · rw [van z zero,mul_zero]
  exact (mul_eq_zero.mp prod).resolve_left nz

private theorem combo_eval {a b : ℕ} (out : Fin b → Poly k a) (w : Vec k b) (x : Vec k a) :
    eval x (Fintype.linearCombination k out w)=w ⬝ᵥ (fun i ↦ eval x (out i)) := by
  simp only [Fintype.linearCombination_apply,map_sum,smul_eq_C_mul,map_mul,eval_C,dotProduct]

namespace QuaternaryBaseFrame
variable {M : NormalForms k 4 4}

/-- When all the linear-in-fibre terms lie in one output line, the
quotient by that line consists of three binary quadrics: their six
quadratic products lie in the five-dimensional space of binary quartics. -/
theorem fixedOutput_quadraticRelation [Infinite k] (D : QuaternaryBaseFrame M)
    (w : Vec k 4) (nw : w≠0) (fixed : ∀ x y,D.columns x y∈k ∙ w) :
    ∃ R : Poly k 4,R≠0 ∧ R.IsHomogeneous 2 ∧ aeval M.outputs R=0 := by
  let W := k ∙ w
  have sum := W.finrank_quotient_add_finrank
  rw [finrank_fin_fun,show finrank k W=1 from finrank_span_singleton nw] at sum
  let E := (finBasisOfFinrankEq k (Vec k 4 ⧸ W) (show finrank k (Vec k 4 ⧸ W)=3 by omega)).equivFun
  let L := E.toLinearMap.comp W.mkQ
  have onto : Function.Surjective L := E.surjective.comp W.mkQ_surjective
  have kill (x y) : L (D.columns x y)=0 := E.map_eq_zero_iff.mpr ((Submodule.Quotient.mk_eq_zero W).mpr (fixed x y))
  let I := D.source.toLinearMap.comp (LinearMap.inl k (Vec k 2) (Vec k 2))
  let Q (i : Fin 3) := linearPullback I (Fintype.linearCombination k M.outputs (L.toMatrix'.row i))
  have hom (i) : (Q i).IsHomogeneous 2 := by
    apply homogeneous_linearPullback
    rw [Fintype.linearCombination_apply]
    exact (homogeneousSubmodule (Fin 4) k 2).sum_mem fun j _ ↦
      (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (M.quadratic j)
  have read (x) : (fun i ↦ eval x (Q i))=L (M.mapValue (D.source (x,0))) := by
    funext i
    rw [←L.toMatrix'_mulVec,show Q i=linearPullback I _ from rfl,eval_linearPullback,combo_eval]
    rfl
  obtain ⟨R,nr,hR,relation⟩ := relation_of_dimension (d:=2) Q hom (by decide)
  refine ⟨linearPullback L R,?_,homogeneous_linearPullback L hR,?_⟩
  · intro zero
    apply nr
    apply MvPolynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := onto y
    rw [←eval_linearPullback L x R,zero]
    simp
  · apply MvPolynomial.funext
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := D.source.surjective z
    change aeval (R:=k) _ (aeval M.outputs _)=_
    rw [comp_aeval_apply,map_zero]
    change eval (M.mapValue (D.source (x,y))) (linearPullback L R)=0
    rw [eval_linearPullback,D.split_columns,map_add,kill,add_zero,←read]
    have test := congrArg (aeval (R:=k) x) relation
    rw [comp_aeval_apply,map_zero] at test
    exact test

/-- On the open set where a mixed minor is nonzero, the mixed tensor
covers the values of the full map. Its span is all four output
coordinates, and its Segre determinant is therefore a nonzero equation. -/
theorem fullMixed_quadraticRelation [IsAlgClosed k] [CharZero k] (D : QuaternaryBaseFrame M)
    {d : ℕ} {P : Poly k 4} (hom : P.IsHomogeneous d) (nonlinear : 2≤d) (irr : Irreducible P)
    (rel : ∀ z,eval (M.mapValue z) P=0) {i h : Fin 4} {j l : Fin 2} (minor : D.mixedMinor i h j l≠0) :
    ∃ R : Poly k 4,R≠0 ∧ R.IsHomogeneous 2 ∧ aeval M.outputs R=0 := by
  let X := (LinearMap.fst k (Vec k 2) (Vec k 2)).comp D.source.symm.toLinearMap
  let V := linearPullback X (D.mixedMinor i h j l)
  have coord (x y) : X (D.source (x,y))=x := congrArg Prod.fst (D.source.symm_apply_apply (x,y))
  have nz : V≠0 := by
    intro eq
    apply minor
    apply MvPolynomial.funext
    intro x
    have test := congrArg (eval (D.source (x,0))) eq
    rw [show V=linearPullback X _ from rfl,eval_linearPullback,coord,map_zero] at test
    simpa only [map_zero] using test
  have cover (z) (hz : eval z V≠0) : ∃ x y,M.mapValue z=D.mixed (binarySegre x y) := by
    obtain ⟨⟨x,u⟩,rfl⟩ := D.source.surjective z
    rw [show V=linearPullback X _ from rfl,eval_linearPullback,coord] at hz
    obtain ⟨v,hv⟩ := D.centre_mem_columns hom nonlinear irr rel x (D.rank_of_mixedMinor hz)
    exact ⟨x,v+u,(D.split_columns x u).trans ((congrArg (·+D.columns x u) hv.symm).trans
      ((D.columns x).map_add v u).symm)⟩
  have onto : Function.Surjective D.mixed := by
    by_contra no
    have proper : D.mixed.range≠⊤ := fun top ↦ no (LinearMap.range_eq_top.mp top)
    obtain ⟨f,nf,sub⟩ := D.mixed.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr proper)
    let c := (dotProductEquiv k (Fin 4)).symm f
    have val (v) : c ⬝ᵥ v=f v := DFunLike.congr_fun ((dotProductEquiv k _).apply_symm_apply f) v
    let G := Fintype.linearCombination k M.outputs c
    have zero : G=0 := zero_of_nonzero_open nz (fun z hz ↦ by
      obtain ⟨x,y,eq⟩ := cover z hz
      rw [show G=Fintype.linearCombination k M.outputs c from rfl,combo_eval]
      change c ⬝ᵥ M.mapValue z=0
      rw [val,eq]; exact sub (LinearMap.mem_range_self _ _))
    have nc : c=0 := M.independent.fintypeLinearCombination_injective (zero.trans (map_zero _).symm)
    exact nf ((dotProductEquiv k _).symm.map_eq_zero_iff.mp nc)
  let e := LinearEquiv.ofBijective D.mixed ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto,onto⟩
  let D₀ : Poly k 4 := MvPolynomial.X 0*MvPolynomial.X 3-MvPolynomial.X 1*MvPolynomial.X 2
  have hD : D₀.IsHomogeneous 2 := ((isHomogeneous_X k 0).mul (isHomogeneous_X k 3)).sub
    ((isHomogeneous_X k 1).mul (isHomogeneous_X k 2))
  let R := linearPullback e.symm.toLinearMap D₀
  refine ⟨R,?_,homogeneous_linearPullback _ hD,zero_of_nonzero_open nz ?_⟩
  · intro eq
    let v : Vec k 4 := ![1,0,0,1]
    have test := congrArg (eval (e v)) eq
    simp [R,D₀,eval_linearPullback,v] at test
  intro z hz
  obtain ⟨x,y,good⟩ := cover z hz
  change aeval (R:=k) z (aeval M.outputs R)=0
  rw [comp_aeval_apply]
  change eval (M.mapValue z) R=0
  rw [good,show R=linearPullback e.symm.toLinearMap D₀ from rfl,eval_linearPullback]
  change eval (e.symm (e (binarySegre x y))) D₀=0
  simp [D₀,binarySegre]; ring

end QuaternaryBaseFrame

/-- Four essential independent quaternary quadrics through a common
line defining an integral projective surface have a quadratic relation. -/
theorem quaternaryBaseLine_quadricRelation [IsAlgClosed k] [CharZero k] (M : NormalForms k 4 4)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (base : ∀ y∈U,M.mapValue y=0)
    (essential : ∀ z,(∀ i,z∈vertex (M.outputs i)) → z=0) {d : ℕ} {P : Poly k 4}
    (hom : P.IsHomogeneous d) (nonlinear : 2≤d) (irr : Irreducible P) (van : ∀ z,eval (M.mapValue z) P=0) :
    ∃ R : Poly k 4,R≠0 ∧ R.IsHomogeneous 2 ∧ aeval M.outputs R=0 := by
  obtain ⟨D⟩ := quaternaryBaseFrame_exists M U two base
  by_cases minors : ∀ i h j l,D.mixedMinor i h j l=0
  · rcases D.mixedMinor_dichotomy minors with ⟨w,nw,fixed⟩|⟨y,ny,fixed⟩
    · exact D.fixedOutput_quadraticRelation w nw fixed
    · have zero := essential (D.source (0,y)) (D.commonKernel_vertex y fixed)
      exact (ny (congrArg Prod.snd (D.source.map_eq_zero_iff.mp zero))).elim
  push Not at minors
  obtain ⟨i,h,j,l,minor⟩ := minors
  exact D.fullMixed_quadraticRelation hom nonlinear irr van minor

end DimensionGrowth
