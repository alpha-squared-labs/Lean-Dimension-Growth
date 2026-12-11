/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricEndpointGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! The genuinely rank-two mixed output of the single-line count with surface image has all nonzero
level sets contained in a union of two affine lines. The source and output
coordinates may both be geometric. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.SingleLineOrdinaryRuling
variable {k : Type} [Field k] {M : NormalForms k 4 4}

structure RankTwoModel (M : NormalForms k 4 4) where
  source : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2)
  output : Vec k 4 ≃ₗ[k] Vec k 4
  mixed : Vec k 2 ≃ₗ[k] Dual k (Vec k 2)
  residual : Vec k 2 → k
  residual_zero : residual 0=0
  formula : ∀ t,let x := (source t).1;let z := (source t).2
    output (M.mapValue t)=![x 0^2,x 0*x 1,x 1^2,mixed x z+residual x]

private theorem binarySquare_sign {x p : Vec k 2} (eq : binarySquare x=binarySquare p) : x=p ∨ x= -p := by
  have a : x 0^2=p 0^2 := congrFun eq 0
  have b : x 1^2=p 1^2 := congrFun eq 2
  have mix : x 0*x 1=p 0*p 1 := congrFun eq 1
  by_cases np : p 0=0
  · have nx : x 0=0 := by simpa [np] using a
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with h|h
    · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [np,nx,h])
    · exact Or.inr (funext fun i ↦ by fin_cases i <;> simp [np,nx,h])
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with h|h
  · rw [h] at mix
    exact Or.inl (funext fun i ↦ by fin_cases i <;> first | exact h | exact mul_left_cancel₀ np mix)
  · rw [h] at mix
    have h' : x 1= -p 1 := mul_left_cancel₀ np (by linear_combination -mix : p 0*x 1=p 0*(-p 1))
    exact Or.inr (funext fun i ↦ by fin_cases i <;> first | exact h | exact h')

namespace RankTwoModel
variable (D : RankTwoModel M)

def projection : SquareProjection M where
  P := (LinearMap.fst k _ _).comp D.source.toLinearMap
  R := (LinearMap.funLeft k k (![0,1,2] : Fin 3 → Fin 4)).comp D.output.toLinearMap
  ontoP := Prod.fst_surjective.comp D.source.surjective
  ontoR := (LinearMap.funLeft_surjective_of_injective k k _ (by decide : Function.Injective (![0,1,2] : Fin 3 → Fin 4))).comp D.output.surjective
  read x := by
    change D.output (M.mapValue x) ∘ ![0,1,2]=_
    rw [D.formula]
    funext i
    fin_cases i <;> rfl
  base x hx := by
    change (D.source x).1=0 at hx
    apply D.output.map_eq_zero_iff.mp
    rw [D.formula,hx,map_zero,D.residual_zero]
    funext i
    fin_cases i <;> simp

include D in
theorem singleLine : DimensionGrowth.singleLine M.base := by
  let B := D.projection
  have rank := B.P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr B.ontoP,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  refine ⟨B.P.ker,by omega,Set.ext fun x ↦ ?_⟩
  change M.mapValue x.rep=0 ↔ x.rep∈B.P.ker
  exact ⟨fun h ↦ binarySquare_eq_zero.mp (by rw [←B.read,h,map_zero]),B.base _⟩

private def levelMap (x : Vec k 2) : Vec k 4 →ₗ[k] Vec k 3 :=
  LinearMap.pi ![LinearMap.proj 0 ∘ₗ D.projection.P,LinearMap.proj 1 ∘ₗ D.projection.P,
    (D.mixed x).comp ((LinearMap.snd k _ _).comp D.source.toLinearMap)]

private theorem levelMap_surjective (x : Vec k 2) (nx : x≠0) : Function.Surjective (D.levelMap x) := by
  intro v
  obtain ⟨z,eq⟩ := (LinearMap.surjective_iff_ne_zero.mpr (D.mixed.map_ne_zero_iff.mpr nx)) (v 2)
  refine ⟨D.source.symm (![v 0,v 1],z),?_⟩
  funext i
  fin_cases i <;> simp [levelMap,projection,eq]

include D in
/-- Both possible signs of the binary coordinates have a one-dimensional
affine fibre of the remaining mixed linear equation. -/
theorem nonzeroLevels [Infinite k] (y : Vec k 4) (ny : y≠0) : affineDim (M.fiber y)≤1 := by
  let B := D.projection
  have slopeNZ {t : Vec k 4} (hit : M.mapValue t=y) : B.P t≠0 := fun h ↦ ny (hit.symm.trans (B.base _ h))
  let offset (x : Vec k 2) : Vec k 3 := ![x 0,x 1,D.output y 3-D.residual x]
  let S (x : Vec k 2) := {t : Vec k 4 | D.levelMap x t=offset x}
  have dim (x : Vec k 2) (nx : x≠0) : dimAtMost (S x) 1 := by
    have rk := (D.levelMap x).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (D.levelMap_surjective x nx),finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
    have h := affineLinearFibre_dimension (D.levelMap x) (offset x)
    rw [show finrank k (D.levelMap x).ker=1 by omega] at h
    exact h
  have land (t : Vec k 4) (ht : M.mapValue t=y) : t∈S (B.P t) := by
    have eq := congrFun ((D.formula t).symm.trans (congrArg D.output ht)) 3
    change D.mixed (B.P t) (D.source t).2+D.residual (B.P t)=D.output y 3 at eq
    change D.levelMap (B.P t) t=offset (B.P t)
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact eq_sub_of_add_eq eq
  apply affineDim_le_of_dimAtMost (d:=1)
  rcases (M.fiber y).eq_empty_or_nonempty with empty|⟨p,hp⟩
  · exact Or.inl empty
  have nz := slopeNZ hp
  apply dimAtMost_subset _ (dimAtMost_union (dim (B.P p) nz) (dim (-B.P p) (neg_ne_zero.mpr nz)))
  intro t ht
  have eq : binarySquare (B.P t)=binarySquare (B.P p) := by rw [←B.read,←B.read,show M.mapValue t=y from ht,show M.mapValue p=y from hp]
  rcases binarySquare_sign eq with yes|yes
  · exact Or.inl (yes ▸ land t ht)
  · exact Or.inr (yes ▸ land t ht)

end RankTwoModel
end DimensionGrowth.SingleLineOrdinaryRuling
