/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputTripleAxisReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisFrame

/-! In a ground-field presentation the triple-root identity on the
base line removes the zw² coefficient. The original ten-coordinate
cubic then has residual gw³, including g=0. -/
public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth
open SixOutputMixedFrame

theorem sixOutput_tripleAxis_splitFrame {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] (grid : Finset k) (size : 2<grid.card)
    (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (H : NormalForms k 4 6) (shape : sixOutputTripleAxisSystem H.geometricModel)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) :
    ∃ (E : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (g : k),
      ∀ a x,eval (E.symm (a,x)) F=dot a (values x)+g*(x 3)^3 := by
  let φ := algebraMap k (Alg k)
  have zero := shape.1.1
  obtain ⟨p,np,on,rk⟩ := zero.2.2.2.2.1
  obtain ⟨S,L,J,c,out,res,_,_,_,coeff,ray⟩ := groundNormalForm grid size H zero.1 ⟨p,np,on,rk⟩
  obtain ⟨f,crit⟩ := shape.1.2 p np on rk
  obtain ⟨c₀,c₁,c₂⟩ := singularLift_mixedCoefficients H S L J c out res coeff ray p np rk
    (zero.2.2.2.2.2 p np on rk) f crit
  let w : Vec k 4 := ![0,0,0,1]
  let W := extendVec φ (S w)
  have hbase : H.mapValue (S w)=0 := by rw [out,show values w=0 by funext i;fin_cases i <;> simp [values,w],map_zero]
  have base : H.geometricModel.mapValue W=0 := funext fun i ↦
    (MvPolynomial.map_eval φ (S w) (H.outputs i)).symm.trans ((congrArg φ (congrFun hbase i)).trans φ.map_zero)
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (ray p rk.le)
  have ns : s≠0 := fun h ↦ np (by simpa only [h,zero_smul] using hs.symm)
  have move : s⁻¹ • p=extendVec φ (S (axis k)) := by rw [←hs,inv_smul_smul₀ ns]; rfl
  have triple := shape.2 p np on rk W base s⁻¹ 1
  rw [move,one_smul,one_pow,one_mul] at triple
  have coords : extendVec φ (S (axis k))+W=extendVec φ (S (axis k+w)) := by
    rw [map_add]
    exact funext fun i ↦ (φ.map_add _ _).symm
  rw [coords] at triple
  have same : eval (S (axis k+w)) H.residual=eval (S w) H.residual :=
    φ.injective (((MvPolynomial.map_eval φ _ _).trans triple).trans (MvPolynomial.map_eval φ _ _).symm)
  rw [res,res] at same
  have c₃ : c 3=0 := by
    simpa [axis,w,values,remainder,dot,Fin.sum_univ_succ,c₀,c₁,c₂] using same
  obtain ⟨E,stand⟩ := changeAndShear F e S L J (fun x ↦ dot c (remainder x))
    (fun a x ↦ by rw [form,out,res,add_assoc])
  refine ⟨E,c 4,fun a x ↦ ?_⟩
  rw [stand]
  congr 1
  simp [remainder,dot,Fin.sum_univ_succ,c₀,c₁,c₂,c₃]

end DimensionGrowth
