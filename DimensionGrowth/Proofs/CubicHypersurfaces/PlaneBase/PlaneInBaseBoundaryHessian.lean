/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseResiduePresentation
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHyperplane
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftProperIntersection
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.Algebra.MvPolynomial.Funext

/-! The transverse Hessian rank on the vertex of the essential boundary.
A geometric free four-space is totally isotropic and a full ambient Hessian
pairs its restricted radical into the annihilator of the boundary vertex. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- In every essential presentation of the marked boundary the restricted
radical of each nondegenerate Hessian has dimension precisely m+1. -/
theorem planeBase_boundaryHessianRadical {k : Type} [Field k] [Infinite k] {m : ℕ} {F : Poly k 8}
    (hom : F.IsHomogeneous 3) (M : NormalForms k 4 4) (L : Vec k 8 →ₗ[k] Vec k 4 × Vec k 4)
    (onto : Function.Surjective L) (form : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (y : Module.Dual k (Vec k 4)) (vanish : ∀ z,y z=0 → M.mapValue z=0)
    (C : Poly k m) (hC : C.IsHomogeneous 3) (essential : effective C=m)
    (Y : Module.Dual k (Vec k 8)) (Z : Vec k 8 →ₗ[k] Vec k m) (independent : Function.Surjective (Y.prod Z))
    (marked : ∀ x,Y x=0 ↔ y (L x).2=0) (restrict : ∀ x,Y x=0 → eval x F=eval (Z x) C)
    (p : Vec k 8) (full : (hessian F p).rank=8) :
    finrank k (restrictedMatrixRadical (hessian F p) (Y.prod Z).ker)=m+1 := by
  let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp L
  let A := N.ker
  let U := (Y.prod Z).ker
  let B := hessian F p
  have ontoN : Function.Surjective N := fun w ↦ by
    obtain ⟨v,read⟩ := onto (0,w)
    exact ⟨v,congrArg Prod.snd read⟩
  have widthA := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ontoN,finrank_top,finrank_fin_fun,finrank_fin_fun] at widthA
  have dimA : finrank k A=4 := by change finrank k N.ker=4;omega
  have width := (Y.prod Z).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr independent,finrank_top,Module.finrank_prod,finrank_self,finrank_fin_fun,finrank_fin_fun] at width
  have dimU : 1+m+finrank k U=8 := width
  let V := Fintype.linearCombination k (fun j ↦ pderiv j C)
  have dims : effective C+finrank k V.ker=m := (vertex_kernel_rank C).2
  have trivial := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (show finrank k V.ker=0 by omega))
  have incl : A≤U := by
    intro v hv
    have normal : (L v).2=0 := hv
    have yv : Y v=0 := (marked v).mpr (normal ▸ y.map_zero)
    have invariant (z) : eval (z+Z v) C=eval z C := by
      obtain ⟨x,pos⟩ := independent (0,z)
      have yx : Y x=0 := congrArg Prod.fst pos
      have zx : Z x=z := congrArg Prod.snd pos
      have zero := vanish _ ((marked x).mp yx)
      have ysum : Y (x+v)=0 := by rw [map_add,yx,yv,zero_add]
      rw [←zx,←Z.map_add,←restrict _ ysum,←restrict _ yx,form,form,map_add,Prod.snd_add,normal,add_zero,zero]
      simp [dot]
    have dead : V (Z v)=0 := by
      apply MvPolynomial.funext
      intro z
      exact (translationOnSubspace_polar hC ⊤ (Z v) (fun w _ ↦ invariant w) z Submodule.mem_top).trans (map_zero _).symm
    have zv := trivial (dead.trans V.map_zero.symm)
    exact Prod.ext yv zv
  have isotropic (x) (hx : x∈A) (z) (hz : z∈A) : z ⬝ᵥ B *ᵥ x=0 := by
    have mixed := normalModel_mixedPair hom M L form p x z (show (L x).2=0 from hx)
    rw [show (L z).2=0 from hz] at mixed
    change z ⬝ᵥ B *ᵥ x=_ at mixed
    simpa [polar] using mixed
  let R := restrictedMatrixRadical B U
  have lower : finrank k A+finrank k A≤finrank k U+finrank k R := restrictedMatrix_isotropicDimension B A U incl isotropic
  have nondeg : Function.Injective B.mulVecLin := by
    have dims := B.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun,show B.rank=8 from full] at dims
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have annihilator : R.map B.mulVecLin≤coordinateAnnihilator U := by
    rintro _ ⟨v,hv,rfl⟩
    apply (mem_coordinateAnnihilator U _).mpr
    intro z hz
    exact (dotProduct_comm _ _).trans (((mem_restrictedMatrixRadical B U v).mp hv).2 z hz)
  have upper := Submodule.finrank_mono annihilator
  have same := (Submodule.equivMapOfInjective B.mulVecLin nondeg R).finrank_eq
  have codim := coordinateAnnihilator_rank U
  have cap : finrank k R≤finrank k (coordinateAnnihilator U) := same.le.trans upper
  have dual : finrank k U+finrank k (coordinateAnnihilator U)=8 := codim
  change finrank k R=m+1
  clear same upper codim annihilator
  omega

end DimensionGrowth
