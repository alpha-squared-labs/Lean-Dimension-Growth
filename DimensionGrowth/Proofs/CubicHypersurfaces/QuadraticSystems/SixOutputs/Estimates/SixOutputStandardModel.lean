/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisCritical
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureMixedSlices

/-! The normalized six quadratic outputs, their rank-one projection kernel,
and the corresponding exceptional output plane over the ground field. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.SixOutputPureAxis
open SixOutputMixedFrame PureMixedLine
variable {k : Type} [Field k]

private def quadrics (k : Type) [Field k] : Fin 6 → Poly k 4 :=
  ![X 0^2,X 0*X 1,X 1^2,X 0*X 3,X 1*X 2,X 1*X 3]

private theorem evaluate (s : Vec k 4) : (fun i ↦ eval s (quadrics k i))=values s := by
  funext i;fin_cases i <;> simp [quadrics,values]

private def model (k : Type) [Field k] : NormalForms k 4 6 where
  outputs := quadrics k
  quadratic i := by
    fin_cases i <;> first | exact isHomogeneous_X_pow _ _ | exact (isHomogeneous_X k _).mul (isHomogeneous_X k _)
  residual := 0
  cubic := isHomogeneous_zero _ _ _
  independent := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq
    have test (s : Vec k 4) : ∑ i,c i*values s i=0 := by
      have h := congrArg (eval s) eq
      simpa only [map_sum,smul_eq_C_mul,map_mul,eval_C,map_zero,←evaluate] using h
    have a := test ![1,0,0,0]
    have b := test ![0,1,0,0]
    have c₁ := test ![1,1,0,0]
    have c₃ := test ![1,0,0,1]
    have c₄ := test ![0,1,1,0]
    have c₅ := test ![0,1,0,1]
    simp [Fin.sum_univ_succ,values] at a b c₁ c₃ c₄ c₅
    intro i;fin_cases i <;> simp_all

private def projection (k : Type) [Field k] : Vec k 7 →ₗ[k] Vec k 6 :=
  LinearMap.funLeft k k (![0,1,2,4,5,6] : Fin 6 → Fin 7)

private def direction (k : Type) [Field k] : Vec k 2 := ![1,0]

private theorem kernel :
    (projection k).ker=k ∙ ![0,0,0,(direction k) 0*(direction k) 0,(direction k) 0*(direction k) 1,
      (direction k) 1*(direction k) 0,(direction k) 1*(direction k) 1] := by
  ext v
  constructor
  · intro hv
    have eq : projection k v=0 := hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨v 3,?_⟩
    have h (i : Fin 6) : v ((![0,1,2,4,5,6] : Fin 6 → Fin 7) i)=0 := congrFun eq i
    funext j
    fin_cases j <;> simp [direction] <;>
      first | exact (h 0).symm | exact (h 1).symm | exact (h 2).symm | exact (h 3).symm | exact (h 4).symm | exact (h 5).symm
  · intro hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    change projection k _=0
    rw [map_smul]
    have van : projection k ![0,0,0,(direction k) 0*(direction k) 0,(direction k) 0*(direction k) 1,
        (direction k) 1*(direction k) 0,(direction k) 1*(direction k) 1]=0 := by
      funext i;fin_cases i <;> simp [projection,LinearMap.funLeft,direction]
    rw [van,smul_zero]

private theorem presentation (x : Vec k 4) :
    (model k).mapValue ((LinearEquiv.refl k _) x)=projection k (baseLineQuadraticValue x) := by
  change (fun i ↦ eval x (quadrics k i))=_
  rw [evaluate]
  funext i;fin_cases i <;> rfl

private def planeMap (k : Type) [Field k] : Vec k 2 →ₗ[k] Vec k 6 where
  toFun x := plane (x 0) (x 1)
  map_add' x y := by funext i;fin_cases i <;> simp [plane]
  map_smul' c x := by funext i;fin_cases i <;> simp [plane]

private theorem ray (x : Vec k 4) : binary x∈k ∙ direction k ↔ x 1=0 := by
  constructor
  · intro h
    obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp h
    simpa [direction,binary] using (congrFun eq 1).symm
  · intro h
    apply Submodule.mem_span_singleton.mpr
    refine ⟨x 0,?_⟩
    funext i;fin_cases i <;> simp [direction,binary,h]

private theorem onPlane (x : Vec k 4) : values x∈(planeMap k).range ↔ x 1=0 := by
  constructor
  · rintro ⟨a,eq⟩
    exact sq_eq_zero_iff.mp (show x 1^2=0 from (congrFun eq 2).symm)
  · intro h
    refine ⟨![x 0^2,x 0*x 3],?_⟩
    funext i;fin_cases i <;> simp [planeMap,plane,values,h]

private theorem sameKeep (p x : Vec k 4) (b r : k) :
    exceptional (model k) (LinearEquiv.refl k _) (direction k) p x b r ↔ keep p x b r := by
  dsimp only [exceptional,keep,LinearEquiv.refl_apply]
  change (_ ∧ (fun i ↦ eval _ (quadrics k i))≠0 ∧ _) ↔ _
  rw [evaluate,ray]
  rfl

private theorem modelValues (x : Vec k 4) : (model k).mapValue x=values x := evaluate x

private theorem modelForm (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (values x)) :
    ∀ a x,eval (e.symm (a,x)) F=dot a ((model k).mapValue x)+eval x (model k).residual := by
  intro a x;simpa only [modelValues,show (model k).residual=0 from rfl,map_zero,add_zero] using form a x

end DimensionGrowth.SixOutputPureAxis
