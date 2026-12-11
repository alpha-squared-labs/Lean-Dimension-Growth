/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputTripleAxisRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateBasePoint
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateMask
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputNormAxisModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateRows

/-! The triple-root table for a free plane with a distinct Galois
conjugate. Its deleted locus is chosen over the counting field before
the additive character. -/
public noncomputable section
namespace DimensionGrowth
open SixOutputConjugate

theorem sixOutput_tripleMovingRows : SixOutputTripleMovingRows := by
  obtain ⟨B,C,pos,est⟩ := model_rows 10
  refine ⟨3,27,B,table,C,pos.le,table_budget,?_⟩
  intro k _ _ E li high _ shape moving
  have large : 3<ringChar k := (le_max_left ..).trans_lt high
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ large.not_ge (Nat.le_of_dvd (by decide)
    ((ringChar.spec k 3).mp (by simpa using h)))⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  obtain ⟨P,e,M,b,same,_,out,res,cx,avoid,mask,active,nb,on,fac,mix,form⟩ :=
    sixOutput_movingTriple_polarBasePoint E li shape moving
  obtain ⟨e',N,c,outputs,factor,mixed,cube,diag,read,unchanged⟩ :=
    sixOutput_normAxis_model E.F e M active b nb on fac mix form
  have visible (y) := (mask y).trans (not_congr (unchanged y).symm)
  have pi : LinearIndependent (Alg k) P.H := out ▸ li
  have eqn : endpointNormalForms P pi=endpointNormalForms E li := by
    unfold endpointNormalForms
    congr
  obtain ⟨Z,complexity,cod,off⟩ := sixOutput_conjugate_deletedLocus e M.ternary
  have open_eq : {x : Vec k 10 | ¬geomGrid Z x}={x | geomGrid P.openSet x} :=
    Set.ext fun y ↦ (off y).trans (mask y).symm
  refine ⟨Z,complexity,cod,fun ψ nt ↦ ?_⟩
  obtain ⟨S,cert,pointwise⟩ := est k P pi (eqn ▸ shape.1.1.2.1) large cx avoid N e' c
    (same ▸ read) visible outputs factor mixed cube diag ψ nt
  refine ⟨S,cert,fun v ↦ ?_⟩
  obtain ⟨r,hr,inside,bound⟩ := pointwise v
  refine ⟨r,hr,inside,?_⟩
  by_cases h : front v=0
  · simpa only [h,ite_true,norm_zero] using (norm_nonneg _).trans bound
  · simpa only [h,ite_false,open_eq,same] using bound

end DimensionGrowth
