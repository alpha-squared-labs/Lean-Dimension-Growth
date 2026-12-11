/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisSystem
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSingularAxisReduction
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation

/-! The residual restricted to the two-dimensional common zero plane is
a scalar multiple of a cube once the double-root case has been removed.
The scalar may vanish. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

def sixOutputTripleAxisSystem (M : NormalForms k 4 6) : Prop :=
  sixOutputSingularAxisSystem M ∧ ∀ p≠0,M.mapValue p=0 → (jacobian M.outputs p).rank=1 →
    ∀ w,M.mapValue w=0 → ∀ a b : k,eval (a • p+b • w) M.residual=b^3*eval w M.residual

/-- Both mixed coefficients of the binary cubic vanish. The singular
lift kills its coefficient at p²w, and absence of a double-root witness
kills the coefficient at pw². -/
theorem sixOutput_tripleAxis_of_noDouble [IsAlgClosed k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (sing : sixOutputSingularAxisSystem M) (noDouble : ¬sixOutputDoubleAxisSystem M) :
    sixOutputTripleAxisSystem M := by
  refine ⟨sing,?_⟩
  intro p np hp rk w hw a b
  obtain ⟨u,lift⟩ := sing.2 p np hp rk
  have van := sing.1.2.2.2.2.2 p np hp rk
  have atW : p ⬝ᵥ gradientAt M.residual w=0 := by
    by_contra nz
    exact noDouble ⟨sing.1.1,sing.1.2.1,sing.1.2.2.1,p,np,hp,rk,van,⟨u,lift⟩,w,hw,nz⟩
  have atP : w ⬝ᵥ gradientAt M.residual p=0 := by
    have eq := congrArg (fun v : Vec k 4 ↦ w ⬝ᵥ v) lift
    rwa [dotProduct_add,dotProduct_transpose_mulVec,singleLine_baseJacobian M sing.1.1 p w hp hw,
      dotProduct_zero,zero_add,dotProduct_zero] at eq
  rw [cubicMixedAddition M.cubic,M.cubic.eval_smul,M.cubic.eval_smul,van,mul_zero,zero_add,
    eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient]
  change _+(b • w) ⬝ᵥ gradientAt M.residual (a • p)+(a • p) ⬝ᵥ gradientAt M.residual (b • w)=_
  simp only [cubicGradient_smul M.cubic,smul_dotProduct,dotProduct_smul,atP,atW,smul_zero,add_zero]

/-- The number-field constants for the double and triple cases are
chosen before the cubic and its height. -/
theorem sixOutput_singularAxis_iff_triple_of_doubleSharp (K : Type) [Field K] [NumberField K] (n : ℕ)
    (doubleSharp : sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputDoubleAxisSystem)) :
    sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputSingularAxisSystem) ↔
      sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputTripleAxisSystem) := by
  constructor
  · rintro ⟨C,cp,count⟩
    exact ⟨C,cp,fun F geo B high ⟨M,form,shape⟩ ↦ count F geo B high ⟨M,form,shape.1⟩⟩
  rintro ⟨C,cp,count⟩
  obtain ⟨D,_,double⟩ := doubleSharp
  refine ⟨max C D,lt_max_of_lt_left cp,?_⟩
  rintro F geo B high ⟨M,form,sing⟩
  by_cases marked : sixOutputDoubleAxisSystem M
  · exact (double F geo B high ⟨M,form,marked⟩).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  exact (count F geo B high ⟨M,form,sixOutput_tripleAxis_of_noDouble M sing marked⟩).weaken
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

end DimensionGrowth
