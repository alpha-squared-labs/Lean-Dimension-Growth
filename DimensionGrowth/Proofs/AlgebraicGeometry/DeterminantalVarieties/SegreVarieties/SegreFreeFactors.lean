/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreFreeRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixGraph
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricImageFactors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! A linear factor involving a selected free direction would force all
accessible Segre outputs to be proportional. Thus the linear components
of a reducible comparison can be counted on the original cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
namespace SegreFreeCoordinateFrame
variable {K : Type} [Field K] {n : ℕ} {F : Poly K n}

private abbrev kept (D : SegreFreeCoordinateFrame F) := eraseSegreCoordinates (Alg K) D.indices
private abbrev delta (D : SegreFreeCoordinateFrame F) := LinearMap.id - D.kept
private abbrev normalMap (D : SegreFreeCoordinateFrame F) := (LinearMap.snd (Alg K) _ _).comp D.frame

private theorem keep_twice (D : SegreFreeCoordinateFrame F) (x : Vec (Alg K) n) :
    D.kept (D.kept x) = D.kept x := by
  funext i
  by_cases h : i∈D.indices <;> simp [eraseSegreCoordinates,h]

private theorem delta_free (D : SegreFreeCoordinateFrame F) (x : Vec (Alg K) n) :
    D.freeMap (D.delta x) = D.freeMap x := by
  have e : D.kept (x-D.kept x)=0 := by rw [map_sub,D.keep_twice,sub_self]
  change (D.frame ((x-D.kept x)-D.kept (x-D.kept x))).1=(D.frame (x-D.kept x)).1
  rw [e,sub_zero]

private theorem delta_normal (D : SegreFreeCoordinateFrame F) (x : Vec (Alg K) n) :
    D.normalMap (D.delta x) = 0 := by
  change (D.frame (x-D.kept x)).2=0
  rw [map_sub,Prod.snd_sub,D.normal,sub_self]

private theorem vector_zero {a : Vec (Alg K) 4} (h : ∀ z, dot a (segreFourValues z)=0) : a=0 := by
  funext j
  fin_cases j
  · simpa [dot,segreFourValues,Fin.sum_univ_four] using h ![1,0,1,0]
  · simpa [dot,segreFourValues,Fin.sum_univ_four] using h ![1,0,0,1]
  · simpa [dot,segreFourValues,Fin.sum_univ_four] using h ![0,1,1,0]
  · simpa [dot,segreFourValues,Fin.sum_univ_four] using h ![0,1,0,1]

theorem pure_ne_zero_of_rank (D : SegreFreeCoordinateFrame F) (rank : 1 ≤ finrank (Alg K) D.freeMap.range) :
    geometric D.pure ≠ 0 := by
  intro zero
  obtain ⟨L,onto,form⟩ := D.pure_rangeModel
  have black (a : D.freeMap.range) : a.val=0 := vector_zero fun z ↦ by
    obtain ⟨x,hx⟩ := onto (a,z)
    simpa only [hx,zero,map_zero] using (form x).symm
  have bot : D.freeMap.range=⊥ := le_bot_iff.mp fun v hv ↦ black ⟨v,hv⟩
  rw [bot,finrank_bot] at rank
  omega

theorem linearFactor_kept (D : SegreFreeCoordinateFrame F) (rank : 2 ≤ finrank (Alg K) D.freeMap.range)
    {H : Poly (Alg K) n} (lin : H.IsHomogeneous 1) (dvd : H ∣ geometric D.pure) (x : Vec (Alg K) n) :
    eval (eraseSegreCoordinates (Alg K) D.indices x) H = eval x H := by
  let l := linearFormEvaluation lin
  have vanish (v : Vec (Alg K) n) (zero : l v=0) : eval v (geometric D.pure)=0 := by
    obtain ⟨g,eq⟩ := dvd
    rw [eq,map_mul,show eval v H=0 from zero,zero_mul]
  by_contra ne
  have nonzero : l (D.delta x) ≠ 0 := by
    change l (x-D.kept x)≠0
    rw [map_sub,sub_ne_zero]
    exact Ne.symm ne
  let e := (l (D.delta x))⁻¹ • D.delta x
  have le : l e=1 := by rw [show e=_ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ nonzero]
  have ne : D.normalMap e=0 := by rw [show e=_ from rfl,map_smul,D.delta_normal,smul_zero]
  have zeroVariation (w : Vec (Alg K) n) (nw : D.normalMap w=0) (lw : l w=0) : D.freeMap w=0 := by
    apply vector_zero
    intro t
    obtain ⟨p,hp⟩ := D.onto (0,t)
    let b := p-l p • e
    have lb : l b=0 := by simp [b,le]
    have nb : D.normalMap b=t := by
      rw [show b=p-l p • e from rfl,map_sub,map_smul,ne,smul_zero,sub_zero]
      change (D.frame p).2=t
      rw [hp]
    have dif := sub_eq_zero.mpr ((vanish (b+w) (by rw [map_add,lb,lw,add_zero])).trans (vanish b lb).symm)
    rw [D.pure_eval,D.pure_eval] at dif
    change dot (D.freeMap (b+w)) (segreFourValues (D.normalMap (b+w))) -
      dot (D.freeMap b) (segreFourValues (D.normalMap b))=0 at dif
    rw [map_add,map_add,nw,add_zero,nb] at dif
    change (_+_) ⬝ᵥ _ - _ ⬝ᵥ _=0 at dif
    rw [add_dotProduct] at dif
    change _ ⬝ᵥ _=0
    linear_combination dif
  have sub : D.freeMap.range ≤ Alg K ∙ D.freeMap e := by
    rintro _ ⟨v,rfl⟩
    have z := zeroVariation (D.delta v - l (D.delta v) • e) (by rw [map_sub,map_smul,D.delta_normal,ne,smul_zero,sub_zero]) (by simp only [map_sub,map_smul,smul_eq_mul,le,mul_one,sub_self])
    rw [map_sub,map_smul,D.delta_free,sub_eq_zero] at z
    exact Submodule.mem_span_singleton.mpr ⟨_,z.symm⟩
  have length : finrank (Alg K) (Alg K ∙ D.freeMap e) ≤ 1 :=
    (finrank_span_le_card {D.freeMap e}).trans (by simp)
  have cap := (Submodule.finrank_mono sub).trans length
  omega

private theorem split_quadric {k : Type} [Field k] {Q : Poly k n} (hom : Q.IsHomogeneous 2)
    (nz : Q≠0) (red : ¬Irreducible Q) :
    ∃ A B : Poly k n,A.IsHomogeneous 1 ∧ B.IsHomogeneous 1 ∧ Q=A*B := by
  have deg := hom.totalDegree nz
  have nu : ¬IsUnit Q := fun h ↦ by have := (isUnit_iff_totalDegree_of_isReduced.mp h).2; omega
  obtain ⟨A,B,eq,na,nb⟩ : ∃ a b,Q=a*b ∧ ¬IsUnit a ∧ ¬IsUnit b := by
    by_contra! reg
    exact red ⟨nu,fun a b e ↦ or_iff_not_imp_left.mpr (reg a b e)⟩
  have prod : A*B≠0 := eq ▸ nz
  have pos {q : Poly k n} (nq : q≠0) (nu : ¬IsUnit q) : q.totalDegree≠0 := by
    intro zero
    obtain ⟨c,e⟩ : ∃ c : k,q=C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp zero⟩
    have nc : c≠0 := by rintro rfl; exact nq (e.trans C_0)
    exact nu (e ▸ nc.isUnit.map (C : k →+* Poly k n))
  have da := pos (left_ne_zero_of_mul prod) na
  have db := pos (right_ne_zero_of_mul prod) nb
  have sum := totalDegree_mul_of_isDomain (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod)
  rw [←eq,deg] at sum
  obtain ⟨a,b⟩ := quadraticLinearFactors_homogeneous (a:=A) (b:=B) (by omega) (by omega) (eq ▸ hom)
  exact ⟨A,B,a,b,eq⟩

theorem reducible_factors (D : SegreFreeCoordinateFrame F) (hom : F.IsHomogeneous 3)
    (rank : 2 ≤ finrank (Alg K) D.freeMap.range) (red : ¬Irreducible (geometric D.pure)) :
    ∃ H Q : Poly (Alg K) n,H.IsHomogeneous 1 ∧ H ≠ 0 ∧ Q.IsHomogeneous 2 ∧
      Irreducible Q ∧ geometric D.pure=H*Q := by
  have cubic : D.pure.IsHomogeneous 3 := hom.sub (homogeneous_linearPullback _ hom)
  have nz := D.pure_ne_zero_of_rank (by omega)
  obtain ⟨H,Q,lin,quad,nh,eq⟩ := linearQuadricProduct (cubic.map _) nz red
  change geometric D.pure=H*Q at eq
  have dH : H∣geometric D.pure := ⟨Q,eq⟩
  refine ⟨H,Q,lin,nh,quad,?_,eq⟩
  by_contra reducible
  have nq : Q≠0 := fun z ↦ nz (by rw [eq,z,mul_zero])
  obtain ⟨A,B,ha,hb,ab⟩ := split_quadric quad nq reducible
  have da : A∣geometric D.pure := ⟨H*B,by rw [eq,ab]; ring⟩
  have db : B∣geometric D.pure := ⟨H*A,by rw [eq,ab]; ring⟩
  apply nz
  apply MvPolynomial.funext
  intro x
  have same : eval x (geometric D.pure)=eval (D.kept x) (geometric D.pure) := by
    change eval x (geometric D.pure)=eval (eraseSegreCoordinates (Alg K) D.indices x) (geometric D.pure)
    simp only [eq,ab,map_mul,D.linearFactor_kept rank lin dH,D.linearFactor_kept rank ha da,
      D.linearFactor_kept rank hb db]
  have z : D.freeMap (D.kept x)=0 := by
    change (D.frame (D.kept x-D.kept (D.kept x))).1=0
    rw [D.keep_twice,sub_self,map_zero]; rfl
  rw [same,D.pure_eval,z,map_zero]
  exact zero_dotProduct _

end SegreFreeCoordinateFrame
end DimensionGrowth
