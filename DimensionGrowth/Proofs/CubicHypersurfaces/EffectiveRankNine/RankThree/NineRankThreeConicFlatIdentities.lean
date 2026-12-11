/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSilentSlope
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! A binary flat identity extends along the conic axis. Its polarization
controls the shear in the tangential quadratic on the singular space. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] {M : Mat k 6} {B : Fin 6 → Poly k 3}

omit [NeZero (2:k)] in
theorem quadricConic_allFlat (V : QuadricConicFrame M B) (bh : ∀ i,(B i).IsHomogeneous 2)
    (c : Poly k 3) (ch : c.IsHomogeneous 3) (marked : V.axis 0=0)
    (silent : quadricZeroCentreOutputs B V.axis=0) (cu : eval V.axis c=0)
    (J : Vec k 6 →ₗ[k] Vec k 6) (all : ∀ r,V.flatSlope c J r) (t : Vec k 3) :
    let W := J.comp V.mixedMap
    M*ᵥW t=V.mixedMap t ∧ quad M (W t)=4*t 0*(gradientAt c V.axis ⬝ᵥ t) := by
  intro W
  let r := Fin.tail (V.coordinates t)
  let a := V.coordinates t 0
  let u := V.axis
  have rep : V.binaryLift r+a • u=t := by
    apply V.coordinates.injective
    rw [map_add,map_smul,V.binaryLift_apply,V.coordinates.apply_symm_apply,show V.coordinates u=Fin.cons 1 0 from V.coordinates.apply_symm_apply _]
    funext i;cases i using Fin.cases <;> simp [r,a,Fin.tail]
  have mu : V.mixedMap u=0 := by
    funext i
    change ((quadricHessian k 3 (B i))*ᵥu) ⬝ᵥ u=0
    rw [dotProduct_comm,←show quad (quadricHessian k 3 (B i)) u=u ⬝ᵥ (quadricHessian k 3 (B i))*ᵥu from rfl,(quadricHessian_spec (bh i)).2.2 u,show eval u (B i)=0 from congrFun silent i,mul_zero]
  have gu : gradientAt c V.axis ⬝ᵥ u=0 := by
    have euler := congrArg (eval u) ch.sum_X_mul_pderiv
    rw [dotProduct_comm]
    simpa only [gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat,
      show eval u c=0 from cu,mul_zero] using euler
  have pair := all r
  have wc : W u=0 := by change J (V.mixedMap u)=0;rw [mu,map_zero]
  rw [←rep,map_add,map_smul,wc,smul_zero,add_zero,map_add,map_smul,mu,smul_zero,add_zero,
    Pi.add_apply,Pi.smul_apply,show u 0=0 from marked,smul_zero,add_zero,dotProduct_add,dotProduct_smul,gu,smul_zero,add_zero]
  exact ⟨pair.1,(sub_eq_zero.mp pair.2).symm⟩

theorem quadricConic_flatShear (M : Mat k 6) (sym : M.IsSymm)
    (W : Vec k 3 →ₗ[k] Vec k 6) (g : Dual k (Vec k 3)) (e : Vec k 3) (one : e 0=1)
    (flat : ∀ t,quad M (W t)=4*t 0*g t) (t : Vec k 3) :
    (W e) ⬝ᵥ M*ᵥ(W t)=2*(g t+t 0*g e) := by
  have eq := flat (e+t)
  have val := flat e
  have tv := flat t
  have asQuad (v : Vec k 6) : quad M v=v ⬝ᵥ M*ᵥv := rfl
  simp only [asQuad,map_add,mulVec_add,dotProduct_add,add_dotProduct,Pi.add_apply,one,
    sym.dotProduct_mulVec_comm (x:=W t) (y:=W e)] at eq val tv
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination eq-val-tv

end DimensionGrowth
