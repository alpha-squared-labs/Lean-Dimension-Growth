/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveTwists
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! Square an additive character sum on a curve and remove the exceptional
translation fibres of the coordinate difference map. The omitted pairs
contribute at most the number of translations times the curve point count. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical ComplexConjugate
namespace DimensionGrowth

variable {k : Type} [Field k] {m : ℕ}

def fourPolarCurvePairs (S T : Set (Vec k m)) : Set (Vec k (m+m)) :=
  {z | front z∈S ∧ back z∈S ∧ front z-back z∉T}

private theorem fourPolar_curveNormSquare [Fintype k] (S : Set (Vec k m)) (ψ : AddChar k ℂ) (v : Vec k m) :
    (↑(‖phaseSum ψ S (dot v)‖^2):ℂ)=phaseSum ψ (fourPolarCurvePairs S ∅)
      (fun z ↦ dot v (front z-back z)) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  unfold phaseSum
  rw [←(Fin.appendEquiv (α:=k) m m).sum_comp,Fintype.sum_prod_type]
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  have left (x y : Vec k m) : front (Fin.append x y)=x := funext fun i ↦ Fin.append_left ..
  have right (x y : Vec k m) : back (Fin.append x y)=y := funext fun i ↦ Fin.append_right ..
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change (if x∈S then ψ (dot v x) else 0)*conj (if y∈S then ψ (dot v y) else 0)=
    if Fin.append x y∈fourPolarCurvePairs S ∅ then ψ (dot v (front (Fin.append x y)-back (Fin.append x y))) else 0
  simp only [fourPolarCurvePairs,Set.mem_ofPred_eq,left,right,Set.notMem_empty,not_false_eq_true,and_true]
  by_cases hx : x∈S <;> by_cases hy : y∈S <;> simp [hx,hy]
  rw [AddChar.starComp_apply (CharP.char_is_prime k (ringChar k)).pos,AddChar.inv_apply,
    ←AddChar.map_add_eq_mul]
  change _=ψ (v ⬝ᵥ (x-y))
  rw [dotProduct_sub,sub_eq_add_neg]
  rfl

theorem fourPolar_curveSquare_omitTranslations [Fintype k]
    (S T : Set (Vec k m)) (ψ : AddChar k ℂ) (v : Vec k m) :
    ‖phaseSum ψ S (dot v)‖^2 ≤ ‖phaseSum ψ (fourPolarCurvePairs S T) (fun z ↦ dot v (front z-back z))‖+
      (T.ncard:ℝ)*S.ncard := by
  let bad := {z : Vec k (m+m) | front z∈S ∧ back z∈S ∧ front z-back z∈T}
  let f (z : Vec k (m+m)) := dot v (front z-back z)
  have split : phaseSum ψ (fourPolarCurvePairs S ∅) f=phaseSum ψ (fourPolarCurvePairs S T) f+phaseSum ψ bad f := by
    unfold phaseSum
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : front x∈S <;> by_cases hy : back x∈S <;> by_cases hz : front x-back x∈T <;>
      simp [fourPolarCurvePairs,bad,hx,hy,hz]
  let mapPair (z : Vec k (m+m)) : Vec k m × Vec k m := (front z-back z,back z)
  have maps : Set.MapsTo mapPair bad (T×ˢS) := fun x hx ↦ ⟨hx.2.2,hx.2.1⟩
  have inject : Function.Injective mapPair := by
    intro x y eq
    have tail : back x=back y := congrArg Prod.snd eq
    have head : front x=front y := by
      have d : front x-back x=front y-back y := congrArg Prod.fst eq
      rw [tail] at d
      simpa only [sub_add_cancel] using congrArg (· + back y) d
    funext j
    cases j using Fin.addCases with
    | left i => exact congrFun head i
    | right i => exact congrFun tail i
  have few := Set.ncard_le_ncard_of_injOn mapPair maps inject.injOn (Set.toFinite _)
  rw [Set.ncard_prod] at few
  have count : (bad.ncard:ℝ)≤(T.ncard:ℝ)*S.ncard := by exact_mod_cast few
  have normEq : ‖phaseSum ψ S (dot v)‖^2=‖phaseSum ψ (fourPolarCurvePairs S ∅) f‖ := by
    simpa only [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] using congrArg norm (fourPolar_curveNormSquare S ψ v)
  rw [normEq,split]
  exact (norm_add_le ..).trans (add_le_add le_rfl ((endpointPhaseSum_le_card ψ bad f).trans count))

end DimensionGrowth
