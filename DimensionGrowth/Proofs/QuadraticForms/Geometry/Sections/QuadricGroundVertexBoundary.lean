/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundVertexFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReducedEffectiveDimension
import Mathlib.Combinatorics.Nullstellensatz

/-! The cubic on the three remaining coordinates of the section has
effective rank three. A geometric square factor in a ternary cubic
would express it using at most two linear forms. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem cubic_geometricSquarefree_of_three_effective {k : Type} [Field k]
    [NeZero (2:Alg k)] [NeZero (3:Alg k)] {m : ℕ} {P : Poly k m}
    (hom : P.IsHomogeneous 3) (full : 3≤effective P) : Squarefree (geometric P) := by
  let G := geometric P
  have big : 3≤effective G := (effective_baseChange (E:=Alg k) P).symm ▸ full
  have nz : G≠0 := by
    intro z
    have small := effective_pullback_le (0 : Vec (Alg k) m →ₗ[Alg k] Vec (Alg k) 2) (0 : Poly (Alg k) 2)
    rw [map_zero,←z] at small
    omega
  by_contra nonsq
  obtain ⟨W,Q,wh,qh,eq⟩ := cubicSquareFactor (hom.map _) nz nonsq
  obtain ⟨w,rfl⟩ := homogeneous_one wh
  obtain ⟨q,rfl⟩ := homogeneous_one qh
  change G=linForm w^2*linForm q at eq
  let L := LinearMap.pi ![dotProductEquiv (Alg k) (Fin m) w,dotProductEquiv (Alg k) (Fin m) q]
  let B : Poly (Alg k) 2 := (X 0)^2*X 1
  have id : G=linearPullback L B := by
    apply MvPolynomial.funext
    intro x
    rw [eq,eval_linearPullback]
    simp [B,L,linForm,dotProduct]
  have bound := effective_pullback_le L B
  rw [←id] at bound
  omega

theorem groundVertexFrame_ternaryBoundary {k : Type} [Field k] [Fintype k]
    [NeZero (2:Alg k)] [NeZero (3:Alg k)] {N n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (large : 3<Fintype.card k) (H : Submodule k (Vec k n))
    (rel : finrank k (sectionVertexSpace F H)+3=finrank k H)
    (E : Vec k n ≃ₗ[k] (Vec k N × Vec k 4)) (M : Mat k N) (B : Vec k 4 →ₗ[k] Vec k N)
    (C : Poly k 4) (ch : C.IsHomogeneous 3) (hyper : ∀ v,v∈H ↔ (E v).2 0=0)
    (model : ∀ x t,eval (E.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C) :
    let P := linearPullback (flagTailLift (k:=k) (b:=3)) C
    P.IsHomogeneous 3 ∧ Squarefree (geometric P) ∧ effective P=3 := by
  intro P
  let b := finBasis k H
  let J := frameEmbedding b
  let T := (LinearMap.funLeft k k Fin.succ).comp
    ((LinearMap.snd k (Vec k N) (Vec k 4)).comp (E.toLinearMap.comp J))
  have image : J.range=H := by
    simp [J,frameEmbedding,LinearMap.range_comp_of_range_eq_top _ b.equivFun.symm.range]
  have gh := homogeneous_linearPullback J hom
  have ph : P.IsHomogeneous 3 := homogeneous_linearPullback _ ch
  have eq : linearPullback J F=linearPullback T P := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ Finset.univ)
    · intro i
      exact ((degreeOf_le_totalDegree _ _).trans (gh.sub (homogeneous_linearPullback T ph)).totalDegree_le).trans_lt
        (by simpa using large)
    intro x _
    rw [map_sub,eval_linearPullback,eval_linearPullback,sub_eq_zero]
    let v := J x
    have inH : v∈H := image ▸ J.mem_range_self x
    have hy := (hyper v).mp inH
    have atV := model (E v).1 (E v).2
    rw [E.symm_apply_apply,hy,zero_mul,zero_mul,zero_add,zero_add] at atV
    change eval v F=eval (T x) (linearPullback flagTailLift C)
    rw [eval_linearPullback,atV]
    apply congrArg (fun t ↦ eval t C)
    ext i
    cases i using Fin.cases with
    | zero => exact hy
    | succ i => rfl
  let K := (Fintype.linearCombination k fun i ↦ pderiv i (linearPullback J F)).ker
  have sub : K.map J≤sectionVertexSpace F H := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨(b.equivFun.symm v).property,?_⟩
    intro x hx
    obtain ⟨u,rfl⟩ : x∈J.range := image.symm ▸ hx
    rw [←eval_linearPullback,←polar_linearPullback,show polar (linearPullback J F) v=0 from hv,map_zero]
  have small : finrank k K≤finrank k (sectionVertexSpace F H) :=
    (Submodule.equivMapOfInjective J (frameEmbedding_injective b) K).finrank_eq.le.trans (Submodule.finrank_mono sub)
  have dim : effective (linearPullback J F)+finrank k K=finrank k H := (vertex_kernel_rank _).2
  have lower := effective_pullback_le_effective T P
  rw [←eq] at lower
  have upper := effective_le_variables P
  have eff : effective P=3 := by omega
  exact ⟨ph,cubic_geometricSquarefree_of_three_effective ph eff.ge,eff⟩

end DimensionGrowth
