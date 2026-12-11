/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariateCubicWeil
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroConicGauss
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums

/-! Exact scalar phase and oscillation along the common free line of
the exceptional pure mixed six-output levels. All twists are in the
original coordinates. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.PureMixedLine
variable {k : Type} [Field k] {n : ℕ}

def phase (F : Poly k n) (h l : Vec k n) (b r : k) (x : Vec k n) : k :=
  b*eval x F+r*eval (x+h) F+dot l x

def quadratic (F : Poly k n) (h g : Vec k n) (b r : k) (x : Vec k n) : k :=
  (b • x+r • (x+h)) ⬝ᵥ gradientAt F g

def linear (F : Poly k n) (h l g : Vec k n) (b r : k) (x : Vec k n) : k :=
  b*(g ⬝ᵥ gradientAt F x)+r*(g ⬝ᵥ gradientAt F (x+h))+l ⬝ᵥ g

private theorem onLine [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (x g : Vec k n) (t : k) :
    eval (x+t • g) F=eval x F+t^3*eval g F+t*(g ⬝ᵥ gradientAt F x)+t^2*(x ⬝ᵥ gradientAt F g) := by
  have eq := cubic_add_polars hom x (t • g)
  simp only [hom.eval_smul,eval_polar_eq_dot_gradient,cubicGradient_smul hom] at eq
  change eval (x+t • g) F=eval x F+t^3*eval g F+(t • g) ⬝ᵥ gradientAt F x+x ⬝ᵥ (t^2 • gradientAt F g) at eq
  rwa [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at eq

theorem phase_onLine [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (h l g : Vec k n) (b r : k) (x : Vec k n) (t : k) :
    phase F h l b r (x+t • g)=cubicValue ((b+r)*eval g F) (quadratic F h g b r x)
      (linear F h l g b r x) (phase F h l b r x) t := by
  change b*eval (x+t • g) F+r*eval (x+t • g+h) F+l ⬝ᵥ (x+t • g)=_
  rw [add_right_comm x (t • g) h,onLine hom x g t,onLine hom (x+h) g t,dotProduct_add,dotProduct_smul,smul_eq_mul]
  simp only [cubicValue,quadratic,linear,phase,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [show dot l x=l ⬝ᵥ x from rfl]
  ring

/-- A singular lift of the common free direction eliminates both
leading coefficients for all shifts, scales and basepoints. -/
theorem singular_coefficients (F : Poly k n) (g : Vec k n) (zero : eval g F=0) (sing : gradientAt F g=0)
    (h : Vec k n) (b r : k) (x : Vec k n) :
    (b+r)*eval g F=0 ∧ quadratic F h g b r x=0 := by
  simp only [zero,mul_zero,quadratic,sing,dotProduct_zero,and_self]

variable [Fintype k] [NeZero (2:k)] [NeZero (3:k)]

/-- Exact linear orthogonality when the cubic and quadratic terms
vanish, and a square-root bound whenever either leading term survives. -/
theorem line_sum (F : Poly k n) (hom : F.IsHomogeneous 3) (h l g : Vec k n) (b r : k) (x : Vec k n)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (p3 : ringChar k≠3) :
    let A := (b+r)*eval g F
    let B := quadratic F h g b r x
    let L := linear F h l g b r x
    let S := ∑ t : k,ψ (phase F h l b r (x+t • g))
    (A≠0 → ‖S‖≤2*Real.sqrt (residueSize k)) ∧
    (A=0 → B≠0 → ‖S‖=Real.sqrt (residueSize k)) ∧
    (A=0 → B=0 → S=(if L=0 then (Fintype.card k:ℂ) else 0)*ψ (phase F h l b r x)) := by
  intro A B L S
  let D := phase F h l b r x
  have value : S=cubicCharacterSum ψ A B L D := Finset.sum_congr rfl (fun t _ ↦ congrArg ψ (phase_onLine F hom h l g b r x t))
  refine ⟨fun na ↦ value ▸ cubicCharacterSum_bound ψ nt p3 A B L D na,?_,?_⟩
  · intro za nb
    rw [value]
    change ‖∑ t : k,ψ (A*t^3+B*t^2+L*t+D)‖=_
    simp only [za,zero_mul,zero_add,ψ.map_add_eq_mul,←Finset.sum_mul,norm_mul,AddChar.norm_apply,mul_one]
    have complete := completeSquare ψ odd B L nb
    simp only [ψ.map_add_eq_mul] at complete
    rw [complete,norm_mul,AddChar.norm_apply,one_mul]
    exact gauss_norm ψ nt odd nb
  · intro za zb
    rw [value]
    change (∑ t : k,ψ (A*t^3+B*t^2+L*t+D))=_
    simp only [za,zb,zero_mul,zero_add,ψ.map_add_eq_mul,←Finset.sum_mul]
    exact congrArg (·*ψ D) (linearOrthogonality ψ nt L)

end DimensionGrowth.PureMixedLine
