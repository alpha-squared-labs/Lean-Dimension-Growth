/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisDeterminant

/-! On the parallel moment locus the two physical endpoints are collinear.
The resulting binary cubic is absorbed into the two coefficients of the
known pure moving-endpoint phase. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth.SixOutputDoubleAxis
open SixOutputPureAxis
variable {k : Type} [Field k]

def shiftQuadratic (c d P Z t₀ C : k) : k := C+c*Z*t₀^2+d*t₀^3*P
def shiftLinear (d V t₀ L : k) : k := L-d*t₀^3*V

private theorem parallel_of_allowed {P W V U b r x w t₀ : k}
    (p : W=t₀*P) (u : U=V*t₀) (h : allowed P W V U b r x w) : w=t₀*x := by
  have xx := h.2.2.2.2.1
  have xw := h.2.2.2.2.2
  rw [p,u] at xw
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (b*x+r*(x+P))*(w-t₀*x)=0 by linear_combination xw-t₀*xx)).resolve_left h.2.2.2.1

private theorem parallel_phases {P W V U b r x w t₀ : k}
    (p : W=t₀*P) (u : U=V*t₀) (h : allowed P W V U b r x w)
    (c d Z C D L E : k) :
    weightedPhase c d P Z W C D L E b r x w=
      phase P W (shiftQuadratic c d P Z t₀ C) D (shiftLinear d V t₀ L) E r x w := by
  have col := parallel_of_allowed p u h
  have xx := h.2.2.2.2.1
  rw [col,p]
  dsimp [weightedPhase,phase,shiftQuadratic,shiftLinear]
  linear_combination d*t₀^3*x*xx

variable [Fintype k]
/-- This equality is on scalar sums with both endpoint masks. It removes the
binary cubic exactly on the parallel locus. -/
theorem scalarTrace_parallel (ψ : AddChar k ℂ) (c d P Z W V U T C D L E t₀ : k)
    (p : W=t₀*P) (u : U=V*t₀) (hv : T=V*t₀^2) :
    scalarTrace ψ c d P Z W V U T C D L E =
      scalarSum ψ P W V U (shiftQuadratic c d P Z t₀ C) D (shiftLinear d V t₀ L) E := by
  unfold scalarTrace scalarSum
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun w _ ↦ ?_
  by_cases h : allowed P W V U b r x w
  · have col := parallel_of_allowed p u h
    have ww : b*w^2+r*(w+W)^2= -T := by
      rw [col,p,hv]
      linear_combination t₀^2*h.2.2.2.2.1
    rw [ite_eq_left (show selected P W V U T b r x w from ⟨h,ww⟩),ite_eq_left h]
    exact congrArg ψ (parallel_phases p u h ..)
  · simp [selected,h]

/-- Square-root cancellation in the moving endpoint at every parallel
moment with a surviving quadratic coefficient. -/
theorem scalarTrace_parallel_moving (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (c d P Z W V U T C D L E : k) (hp : P≠0) (u : U=V*(W/P)) (hv : T=V*(W/P)^2)
    (quad : shiftQuadratic c d P Z (W/P) C+D*(W/P)≠0) :
    ‖scalarTrace ψ c d P Z W V U T C D L E‖≤residueSize k*(Real.sqrt (residueSize k)+5) := by
  rw [scalarTrace_parallel ψ c d P Z W V U T C D L E (W/P) (div_mul_cancel₀ W hp).symm u hv]
  exact moving_bound ψ nt odd P W V U _ D _ E hp (Or.inl (by
    simpa only [quadraticFactor,mul_div_assoc] using quad))

/-- Outside the two parallel charts a nonzero determinant slope leaves one
scalar partner, or the pure moving quadratic gives a square-root saving. -/
theorem scalarTrace_saving (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (c d P Z W V U T C D L E : k)
    (moving : ∀ t : k,W=t*P → U=V*t → T=V*t^2 → shiftQuadratic c d P Z t C+D*t≠0)
    (stationary : P=0 → W=0 → V≠0 → T=V*(U/V)^2 → False) :
    ‖scalarTrace ψ c d P Z W V U T C D L E‖≤residueSize k*(Real.sqrt (residueSize k)+5) := by
  by_cases hz : slope P W V U T=0
  swap
  · exact (scalarTrace_nonzero_slope ψ c d P Z W V U T C D L E hz).trans
      (by rw [mul_comm (2:ℝ)]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); linarith [Real.sqrt_nonneg (residueSize k)])
  by_cases some : ∃ b r x w,selected P W V U T b r x w
  swap
  · have no (b r x w : k) : ¬selected P W V U T b r x w := fun h ↦ some ⟨b,r,x,w,h⟩
    simp only [scalarTrace,no,ite_false,sum_const_zero,norm_zero]
    unfold residueSize; positivity
  obtain ⟨b,r,x,w,h⟩ := some
  by_cases hp : P=0
  · subst P
    obtain ⟨wp,nv,tv⟩ := stationary_flat hz h
    exact (stationary rfl wp nv tv).elim
  · obtain ⟨_,uv,tv⟩ := moving_flat hp hz h
    exact scalarTrace_parallel_moving ψ nt odd c d P Z W V U T C D L E hp uv tv
      (moving _ (div_mul_cancel₀ W hp).symm uv tv)

end DimensionGrowth.SixOutputDoubleAxis
