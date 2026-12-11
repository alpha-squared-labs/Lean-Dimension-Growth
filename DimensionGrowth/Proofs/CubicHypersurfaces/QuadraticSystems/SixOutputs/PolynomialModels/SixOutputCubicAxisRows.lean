/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubicAxisDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputGroundKernel
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputSplitCubicRows
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows

/-! The geometric marked base direction supplies the original-field
hypotheses of the six-output nonopposite table at the counting prime. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The same bounded deleted locus works for every character, shift and
frequency over the actual residue field. -/
theorem sixOutput_cubicAxis_rows : SixOutputCubicAxisRows := by
  obtain ⟨C,b,pos,estimate⟩ := PureMixedLine.split_cubic_rows
  refine ⟨3,21,b,_,C,pos.le,PureMixedLine.split_cubic_rowBudget,?_⟩
  intro k _ _ F high geo model
  have large : 3 < ringChar k := (le_max_left ..).trans_lt high
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ large.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using h)))⟩
  let φ := algebraMap k (Alg k)
  have odd : (2:Alg k) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))
  have size : 3 < Fintype.card k :=
    large.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨e,H,⟨line,_,_,p,np,on,one,nonzero⟩,form⟩ := sixOutput_cubicAxis_rationalFrame odd geo.1 model
  obtain ⟨T,A,u,z,_,nz,_,values,ker,_,base,_,cover⟩ := sixOutput_groundMixedKernel
    (Finset.univ : Finset k) (by simpa using (show 2 < Fintype.card k by omega)) H line ⟨p,np,on,one⟩
  let axis := T (baseLineCoordinates k z)
  have non : eval axis H.residual ≠ 0 := by
    intro zero
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (cover p one.le)
    apply nonzero
    rw [←eq,H.geometricModel.cubic.eval_smul]
    change _ * eval (extendVec φ axis) (geometric H.residual) = 0
    have image : φ (eval axis H.residual) = eval (extendVec φ axis) (geometric H.residual) :=
      MvPolynomial.map_eval φ axis H.residual
    rw [←image,zero,map_zero,mul_zero]
  let g := e.symm (0,axis)
  have cubic : eval g F ≠ 0 := by
    change eval (e.symm (0,axis)) F ≠ 0
    rwa [form,show dot (0 : Vec k 6) (H.mapValue axis) = 0 from zero_dotProduct _,zero_add]
  obtain ⟨V,rk,fibre⟩ := normalForms_singleLine_zeroFiber H.geometricModel line
  have cod : codimAtLeast {x | H.geometricModel.mapValue x = 0} 2 := by
    refine Or.inr ⟨by decide,?_⟩
    change affineDim (H.geometricModel.fiber 0) ≤ _
    rw [fibre,subspace_affineDim,rk]
  obtain ⟨Z,complexity,codim,mask⟩ := normalOutput_deletedLocus e H H.geometricModel (fun _ ↦ rfl) cod
  refine ⟨Z,complexity,codim,fun ψ nt ↦ ?_⟩
  obtain ⟨S,cert,bound⟩ := estimate k F geo.1 e H T A u z g nz size values ker form
    (congrArg Prod.snd (e.apply_symm_apply (0,axis))) cubic ψ nt (by omega) (by omega)
  refine ⟨S,cert,fun d ↦ ?_⟩
  obtain ⟨a,ha,inside,cap⟩ := bound d
  refine ⟨a,ha,inside,?_⟩
  by_cases zero : front d = 0
  · simpa only [zero,ite_true,norm_zero] using (norm_nonneg _).trans cap
  · simpa only [zero,ite_false,mask] using cap

end DimensionGrowth
