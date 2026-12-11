/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularDirectionRows
import Mathlib.Tactic

/-! On a fixed adapted ray of the moving pencil, solve the longitudinal
output and use exact radical cancellation in the binary sum. Both original
endpoint opens are retained when summing in the longitudinal coordinate. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightSingularDirection
variable {k : Type} [Field k] [Fintype k]

def residual (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (u m : k) : Vec k 3 :=
  let W i := eval h (MovingEightZeroCentre.weights P b H i)
  ![l 0+u*W 0+m*eval ![1,0] (b 0),l 1+u*W 1+m*eval ![1,0] (b 1),l 2+u*W 2+m*eval ![1,0] H]

/-- At `T = λ(1,0)` the scalar equations for the three output coordinates,
with no compatibility condition imposed on the binary quadratic block. -/
def outputs (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8)
    (u r x ξ : k) : Prop :=
  let σ := u/(r*(1-r))
  let v := residual P b H h l u (σ*x^2)
  v 0+(σ*x)*ξ=0 ∧ v 1=0 ∧ v 2=0

def longitudinal (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (u r x : k) : k :=
  let σ := u/(r*(1-r))
  let v := residual P b H h l u (σ*x^2)
  (-v 0)/(σ*x)

private theorem radical_zero (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (row : ∀ j, P.M₀ 1 j=0) (h l : Vec k 8) (u r x : k)
    (active : binaryTerm ψ P b H h l u r x ≠ 0) :
    (l 7+u*eval h (MovingEightZeroCentre.weights P b H 7))+
      (u/(r*(1-r))*x^2)*eval ![1,0] (P.b 1)=0 := by
  let W i := eval h (MovingEightZeroCentre.weights P b H i)
  let t : Vec k 2 := fun i ↦ (l ((![6,7] : Fin 2 → Fin 8) i)+u*W ((![6,7] : Fin 2 → Fin 8) i))+
    u/(r*(1-r))*x^2 * eval ![1,0] (P.b i)
  let c := u/(r*(1-r))*x
  by_contra bad
  apply active
  apply (quadratic_rank_radical ψ nt odd (c • P.M₀) (P.sym₀.smul c) t).2
  refine ⟨Pi.single 1 1,?_,?_⟩
  · funext j
    rw [Matrix.mulVec_single_one]
    change c*P.M₀ j 1=0
    rw [P.sym₀.apply 1 j,row,mul_zero]
  · change t ⬝ᵥ Pi.single 1 1 ≠ 0
    rw [dotProduct_single_one]
    exact bad

private theorem output_iff (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (rad : Bool) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (row : rad = true → ∀ j, P.M₀ 1 j = 0) (h l : Vec k 8) (u r x : k)
    (par : u ≠ 0 ∧ r ≠ 0 ∧ r ≠ 1 ∧ x ≠ 0) (active : binaryTerm ψ P b H h l u r x ≠ 0) (y : k) :
    outputs P b H h l u r x y ↔ y=longitudinal P b H h l u r x ∧
      x ∈ scales (project rad l) (displacement rad P b H h) (ray rad P b H) u r := by
  let σ := u/(r*(1-r))
  let m := σ*x^2
  let v := residual P b H h l u m
  have nz : σ*x ≠ 0 := mul_ne_zero (div_ne_zero par.1 (mul_ne_zero par.2.1 (sub_ne_zero.mpr par.2.2.1.symm))) par.2.2.2
  have coordinate : v 0+(σ*x)*y=0 ↔ y=longitudinal P b H h l u r x := by
    change _ ↔ y = -v 0/(σ*x)
    rw [eq_div_iff nz]; constructor <;> intro e <;> linear_combination e
  let eqn := project rad l + u • displacement rad P b H h + m • ray rad P b H
  have transverse : eqn=0 ↔ v 1=0 ∧ v 2=0 := by
    refine ⟨fun e ↦ ⟨congrFun e 0,congrFun e 1⟩,?_⟩
    intro hv
    funext i
    fin_cases i
    · exact hv.1
    · exact hv.2
    · cases rad
      · change (0:k)+u*0+m*0=0; ring
      · exact radical_zero ψ nt odd P b H (row rfl) h l u r x active
  change (v 0+(σ*x)*y=0 ∧ v 1=0 ∧ v 2=0) ↔ _
  rw [coordinate,←transverse]
  simp [scales,par,eqn,m,σ]

/-- The scalar part of the centred phase remaining after the binary sum.
The derivatives and the shift value are evaluated in the original eight
coordinates, in order `(a₁,a₂,a₀,t₁,t₂,ξ,x₁,x₂)`. -/
def scalarPhase (F : Poly k 8) (P : Pencil k 2) (h l : Vec k 8) (u r x y : k) : k :=
  (u/(r*(1-r)))*x^3*eval ![1,0] P.C + (l 3+u*eval h (pderiv 3 F))*x +
    (l 5+u*eval h (pderiv 5 F))*y + u*eval h F-r*(2*u*eval h F+dot l h)

/-- The original two tests at the translated arguments on this fixed ray. -/
def endpoints (P : Pencil k 2) (H : Poly k 2) (h : Vec k 8) (r x y : k) : Prop :=
  let ok (s : k) := let t : Vec k 2 := ![x+s*h 3,s*h 4]
    y+s*h 5 ≠ 0 ∧ eval t H ≠ 0 ∧ (P.matrix t).det ≠ 0
  ok (-r) ∧ ok (1-r)

/-- The contribution with the actual three output equations, both endpoint
tests and all original longitudinal and quadratic coordinates. -/
def slice (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) : ℂ :=
  (Fintype.card k:ℂ) * ∑ u : k, ∑ r : k, ∑ x : k, if u ≠ 0 ∧ r ≠ 0 ∧ r ≠ 1 ∧ x ≠ 0 then
    ∑ y : k, if outputs P b H h l u r x y ∧ endpoints P H h r x y then
      ψ (scalarPhase F P h l u r x y) * binaryTerm ψ P b H h l u r x else 0 else 0

theorem slice_eq (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (rad : Bool) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (row : rad = true → ∀ j, P.M₀ 1 j=0) (h l : Vec k 8) :
    slice ψ F P b H h l = contribution ψ rad P b H h l
      (fun u r x ↦ scalarPhase F P h l u r x (longitudinal P b H h l u r x))
      (fun u r x ↦ endpoints P H h r x (longitudinal P b H h l u r x)) := by
  classical
  unfold slice contribution
  congr 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro r _
  let X := scales (project rad l) (displacement rad P b H h) (ray rad P b H) u r
  rw [←Finset.sum_filter_of_ne (s:=univ) (p:=fun x ↦ x ∈ X)]
  · apply sum_congr (by simp [X])
    intro x hx
    have inX : x ∈ X := hx
    obtain ⟨nu,nr,no,nx,_⟩ := (mem_filter.mp inX).2
    have par := And.intro nu (And.intro nr (And.intro no nx))
    rw [ite_eq_left par]
    by_cases off : binaryTerm ψ P b H h l u r x = 0
    · simp [off]
    have sol (y) := output_iff ψ nt odd rad P b H row h l u r x par off y
    simp only [sol,show x ∈ scales (project rad l) (displacement rad P b H h) (ray rad P b H) u r from inX,
      and_true,ite_and]
    simp
  · intro x _ nz
    by_contra hx
    have e : (if u ≠ 0 ∧ r ≠ 0 ∧ r ≠ 1 ∧ x ≠ 0 then
        ∑ y : k, if outputs P b H h l u r x y ∧ endpoints P H h r x y then
          ψ (scalarPhase F P h l u r x y)*binaryTerm ψ P b H h l u r x else 0 else 0) = 0 := by
      split_ifs with par
      · by_cases dead : binaryTerm ψ P b H h l u r x = 0
        · simp [dead]
        have sol (y) := output_iff ψ nt odd rad P b H row h l u r x par dead y
        simp [sol,show x ∉ scales (project rad l) (displacement rad P b H h) (ray rad P b H) u r from hx]
      · rfl
    exact nz e

/-- Finite-field rows for the three-output contribution with both original
opens. The sole rank-one large row has joint codimension three by
`exceptional_codim`. -/
theorem slice_rows (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (rad : Bool) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (row : rad = true → ∀ j, P.M₀ 1 j=0) (nonzero : ray rad P b H ≠ 0) (h l : Vec k 8) :
    ‖slice ψ F P b H h l‖ ≤ 2*residueSize k^(5-(P.M₀.rank:ℝ)/2) ∧
      (Fin.append h l ∉ exceptional rad P b H → ‖slice ψ F P b H h l‖ ≤ 2*residueSize k^(4-(P.M₀.rank:ℝ)/2)) := by
  rw [slice_eq ψ nt odd rad F P b H row]
  exact contribution_rows ψ nt odd rad P b H nonzero h l _ _

end DimensionGrowth.MovingEightSingularDirection
