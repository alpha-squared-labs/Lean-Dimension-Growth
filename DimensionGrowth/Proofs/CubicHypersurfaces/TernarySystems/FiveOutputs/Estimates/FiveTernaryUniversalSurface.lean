/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentreTrace
import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFrequencyKernels

/-! A single rational surface for every ordinary nonproportional
square-centre trace. The complementary parameter μ = 0 already lies
in codimension four in the joint displacement and frequency space. -/

@[expose] public noncomputable section
open Matrix
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

/-- The mask, the residual coefficient, and both ruling parameters are
fixed. Only the character and the three Fourier frequencies vary. -/
def FixedSquareSurfaceBound (k : Type) [Field k] [Fintype k] (C : ℝ) : Prop :=
  ∀ (m d e : k) (ψ : AddChar k ℂ),ψ≠1 →
    ‖∑ y : k,∑ s : k,if squareCentreChartOpen 1 1 s y then ψ (squareCentrePhase 0 1 1 1 m d e s y)
      else 0‖≤C*residueSize k

theorem fiveTernary_squareCentre_translate (a μ δ κ m d e s y : k) (hs : s≠0) (ht : s+1≠0) (hy : y≠0) :
    squareCentrePhase a μ δ κ m d e s y=squareCentrePhase 0 μ δ κ (m+κ*a^3)
      (d-2*κ*μ*a^3) (e-3*κ*δ*a-3*κ*μ*a^2) s y := by
  unfold squareCentrePhase squareCentreLeftScalar squareCentreRightScalar
  field_simp
  ring

private theorem squareChart_rescale (μ δ : k) (nm : μ≠0) (nd : δ≠0) (s y : k) :
    squareCentreChartOpen μ δ s ((δ/μ)*y) ↔ squareCentreChartOpen 1 1 s y := by
  have mul : μ*((δ/μ)*y)=δ*y := by field_simp
  have a : μ*((δ/μ)*y)-(s+1)*δ=δ*(y-(s+1)) := by rw [mul];ring
  have b : -μ*((δ/μ)*y)+s*δ=δ*(-y+s) := by rw [neg_mul,mul];ring
  have c : μ*((δ/μ)*y)-(2*s+1)*δ=δ*(y-(2*s+1)) := by rw [mul];ring
  simp only [squareCentreChartOpen,a,b,c,one_mul,mul_one,neg_one_mul,mul_ne_zero_iff]
  have := div_ne_zero nd nm
  tauto

private theorem squarePhase_rescale (μ δ κ m d e s y : k) (nm : μ≠0) (nd : δ≠0) (nk : κ≠0)
    (hs : s≠0) (ht : s+1≠0) (hy : y≠0) :
    let t := δ/μ
    let c := κ*μ*t^3
    squareCentrePhase 0 μ δ κ m d e s (t*y)=c*squareCentrePhase 0 1 1 1 (μ*m/c) (d/c) (t*e/c) s y := by
  dsimp only
  unfold squareCentrePhase squareCentreLeftScalar squareCentreRightScalar
  field_simp
  ring

/-- The original masked sum for μδκ ≠ 0 is covered by the one fixed
surface. Rescaling the additive character preserves nontriviality. -/
theorem fiveTernary_squareCentre_of_fixedSurface [Fintype k] {C : ℝ} (bound : FixedSquareSurfaceBound k C)
    (a μ δ κ m d e : k) (nm : μ≠0) (nd : δ≠0) (nk : κ≠0) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ‖∑ y : k,∑ s : k,if squareCentreChartOpen μ δ s y then ψ (squareCentrePhase a μ δ κ m d e s y) else 0‖
      ≤ C*residueSize k := by
  let t := δ/μ
  let c := κ*μ*t^3
  let M := m+κ*a^3
  let D := d-2*κ*μ*a^3
  let W := e-3*κ*δ*a-3*κ*μ*a^2
  have scale : t≠0 := div_ne_zero nd nm
  have cc : c≠0 := mul_ne_zero (mul_ne_zero nk nm) (pow_ne_zero 3 scale)
  have estimate := bound (μ*M/c) (D/c) (t*W/c) (ψ.mulShift c) (AddChar.IsPrimitive.of_ne_one nt cc)
  apply le_trans (le_of_eq (congrArg norm ?_)) estimate
  rw [←Equiv.sum_comp (Equiv.mulLeft₀ t scale)]
  apply Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  change (if squareCentreChartOpen μ δ s (t*y) then ψ _ else 0)=_
  have mask := squareChart_rescale μ δ nm nd s y
  rw [mask]
  split_ifs with keep
  · rw [AddChar.mulShift_apply]
    apply congrArg ψ
    exact (fiveTernary_squareCentre_translate a μ δ κ m d e s (t*y) keep.1 keep.2.1 (mul_ne_zero scale keep.2.2.1)).trans
      (squarePhase_rescale μ δ κ M D W s y nm nd nk keep.1 keep.2.1 keep.2.2.1)
  · rfl

private def zeroMuFormula : FrequencyFormula 4 8 8 0 where
  base x := ![x 0,x 1,x 2,0,0,0,x 3*x 0,x 3*x 1]
  tests _ _ := Fin.elim0
  base_map f x := funext fun i ↦ by fin_cases i <;> simp
  tests_map _ _ _ := funext fun i ↦ i.elim0

/-- The quartic-pullback base μ=0 is covered using four geometric
parameters, including δ. The remaining eight frequencies are free. -/
theorem fiveTernary_squareCentre_zeroMuSupport :
    ∃ B,∀ (k : Type) [Field k],∃ Z : Set (Vec (Alg k) 16),complexity Z B ∧ codimAtLeast Z 4 ∧
      ∀ (p : Vec k 3) (δ : k) (w : Vec k 8),geomGrid Z (Fin.append (Fin.append p (squareCentreFrequency p 0 δ)) w) := by
  obtain ⟨B,geometry⟩ := zeroMuFormula.ordinary.family.support_bounds
  refine ⟨B,?_⟩
  intro k _
  obtain ⟨cx,dim⟩ := geometry (Alg k)
  refine ⟨_,cx,Or.inr ⟨by decide,dim⟩,?_⟩
  intro p δ w
  let v : Vec k 4 := ![p 0,p 1,p 2,δ]
  have read : zeroMuFormula.base v=Fin.append p (squareCentreFrequency p 0 δ) := by
    funext i
    cases i using (Fin.addCases (m:=3) (n:=5)) with
    | left i => rw [Fin.append_left];fin_cases i <;> rfl
    | right i => rw [Fin.append_right];fin_cases i <;> simp [zeroMuFormula,v,squareCentreFrequency]
  exact read ▸ zeroMuFormula.ordinary_mem v w

end DimensionGrowth
