/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalPhase
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums

/-! For a nonzero residual cubic, each radial slice of the exceptional
surface in the eight-variable endpoint estimates is an ordinary Kloosterman sum, with at most
three more points deleted. The reciprocal coefficient does not vanish
on any ray contributing to the original mask. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def squareCentreRayLinear (a μ δ κ M D E u : k) : k :=
  (δ*M*u^2+D*u+E)/u+κ*(3*(μ-u*δ)*(1+a*u)^2-(2*μ-u*δ)*(1+a*u)^3)/u^3

def squareCentreRayConstant (a μ δ κ M D E u : k) : k :=
  -D-E/u-μ*M+κ*(μ*(1+a*u)^3-3*(μ-u*δ)*(1+a*u))/u^3

/-- Under s = yu, t = 1+yu the cubic terms of order two in t cancel
between the two endpoints. -/
theorem fiveTernary_squareCentre_reciprocal (a μ δ κ M D E u y : k)
    (hu : u≠0) (hy : y≠0) (ht : y*u+1≠0) :
    squareCentrePhase a μ δ κ M D E (y*u) y=
      squareCentreRayLinear a μ δ κ M D E u*(y*u+1)+(κ*(μ-u*δ)/u^3)/(y*u+1)+squareCentreRayConstant a μ δ κ M D E u := by
  unfold squareCentrePhase squareCentreRayLinear squareCentreRayConstant squareCentreLeftScalar squareCentreRightScalar
  field_simp
  ring

private theorem squareCentre_rayBound [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (a μ δ κ M D E u : k) (unit : δ≠0) (cubic : κ≠0) :
    ‖∑ y : k, if squareCentreChartOpen μ δ (y*u) y then ψ (squareCentrePhase a μ δ κ M D E (y*u) y) else 0‖
      ≤ 3+2*Real.sqrt (residueSize k) := by
  by_cases hu : u=0
  · simp [hu,squareCentreChartOpen]; positivity
  by_cases inactive : μ-u*δ=0
  · have skip (y : k) : ¬squareCentreChartOpen μ δ (y*u) y := fun h ↦ h.2.2.2.2.1 (by linear_combination -y*inactive)
    simp only [skip,ite_false,Finset.sum_const_zero,norm_zero]; positivity
  let α := squareCentreRayLinear a μ δ κ M D E u
  let γ := κ*(μ-u*δ)/u^3
  let c := squareCentreRayConstant a μ δ κ M D E u
  let t (y : k) := y*u+1
  let S (y : k) := if squareCentreChartOpen μ δ (y*u) y then ψ (squareCentrePhase a μ δ κ M D E (y*u) y) else 0
  let T (y : k) := if t y=0 then 0 else ψ (α*t y+γ/t y+c)
  have ng : γ≠0 := div_ne_zero (mul_ne_zero cubic inactive) (pow_ne_zero 3 hu)
  have complete : ‖∑ y,T y‖ ≤ 2*Real.sqrt (residueSize k) := by
    have kl := ((quadraticAndScalarSums_proved k ψ nt odd).2 α γ 0).1 (Or.inr (Or.inl ng))
    have eq : (∑ y,T y)=kloostermanSum ψ α γ*ψ c := by
      rw [kloostermanSum,Finset.sum_mul]
      let e := (Equiv.mulRight₀ u hu).trans (Equiv.addRight (1:k))
      rw [←Equiv.sum_comp e (fun t : k ↦ (if t=0 then 0 else ψ (α*t+γ/t))*ψ c)]
      apply Finset.sum_congr rfl
      intro y _
      change (if t y=0 then 0 else ψ (α*t y+γ/t y+c))=(if t y=0 then 0 else ψ (α*t y+γ/t y))*ψ c
      split_ifs <;> simp [AddChar.map_add_eq_mul]
    rw [eq,norm_mul,AddChar.norm_apply,mul_one]
    simpa only [pow_zero,one_mul,kloostermanSum] using kl
  let V : Finset k := {0,δ/(μ-u*δ),δ/(μ-2*u*δ)}
  have same (y : k) (off : y∉V) : S y=T y := by
    have ne : y≠0 ∧ y≠δ/(μ-u*δ) ∧ y≠δ/(μ-2*u*δ) := by simpa [V] using off
    by_cases ht : t y=0
    · have dropped : ¬squareCentreChartOpen μ δ (y*u) y := fun h ↦ h.2.1 ht
      simp [S,T,dropped,ht]
    have kept : squareCentreChartOpen μ δ (y*u) y := by
      refine ⟨mul_ne_zero ne.1 hu,ht,ne.1,?_,?_,?_⟩
      · intro eq
        exact ne.2.1 ((eq_div_iff inactive).mpr (by linear_combination eq))
      · intro eq
        exact (mul_ne_zero ne.1 inactive) (by linear_combination -eq)
      · intro eq
        have slope : y*(μ-2*u*δ)=δ := by linear_combination eq
        have non : μ-2*u*δ≠0 := fun zero ↦ unit (by simpa [zero] using slope.symm)
        exact ne.2.2 ((eq_div_iff non).mpr slope)
    simp only [S,T,kept,ht,ite_true,ite_false]
    exact congrArg ψ (fiveTernary_squareCentre_reciprocal a μ δ κ M D E u y hu ne.1 ht)
  have err : ‖(∑ y,S y)-∑ y,T y‖≤3 := by
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ y : k, if y∈V then (1:ℝ) else 0 := Finset.sum_le_sum (fun y _ ↦ by
        by_cases off : y∉V
        · simp [off,same y off]
        simp only [not_not.mp off,ite_true]
        by_cases keep : squareCentreChartOpen μ δ (y*u) y
        · have non := keep.2.1
          simp only [S,T,keep,show t y≠0 from non,ite_true,ite_false,
            fiveTernary_squareCentre_reciprocal a μ δ κ M D E u y hu keep.2.2.1 non]
          change ‖ψ (α*t y+γ/t y+c)-ψ (α*t y+γ/t y+c)‖≤1
          simp
        · simp only [S,keep,ite_false,zero_sub,norm_neg,T]
          split_ifs <;> simp [AddChar.norm_apply])
      _ = (V.card:ℝ) := by simp
      _ ≤ 3 := by exact_mod_cast (Finset.card_le_three : V.card≤3)
  change ‖∑ y,S y‖≤_
  exact (show ‖∑ y,S y‖≤‖(∑ y,S y)-∑ y,T y‖+‖∑ y,T y‖ by
    simpa only [sub_add_cancel] using norm_add_le ((∑ y,S y)-∑ y,T y) (∑ y,T y)).trans (add_le_add err complete)

/-- With a nonzero residual pure cube, the entire exceptional surface
has size at most q(3+2√q) for every frequency. This includes the
omissions from all six open conditions in the original chart. -/
theorem fiveTernary_squareCentre_nonzeroResidual_sum [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (a μ δ κ M D E : k) (unit : δ≠0) (cubic : κ≠0) :
    ‖∑ y : k, ∑ s : k, if squareCentreChartOpen μ δ s y then ψ (squareCentrePhase a μ δ κ M D E s y) else 0‖
      ≤ residueSize k*(3+2*Real.sqrt (residueSize k)) := by
  let S (s y : k) := if squareCentreChartOpen μ δ s y then ψ (squareCentrePhase a μ δ κ M D E s y) else 0
  have rays (y : k) : (∑ s,S s y)=∑ u,S (y*u) y := by
    by_cases zero : y=0
    · simp [zero,S,squareCentreChartOpen]
    exact (Equiv.sum_comp (Equiv.mulLeft₀ y zero) (fun s ↦ S s y)).symm
  change ‖∑ y,∑ s,S s y‖≤_
  simp_rw [rays]
  rw [Finset.sum_comm]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun u _ ↦ squareCentre_rayBound ψ nt odd a μ δ κ M D E u unit cubic).trans_eq ?_)
  simp [residueSize,mul_add]

end DimensionGrowth
