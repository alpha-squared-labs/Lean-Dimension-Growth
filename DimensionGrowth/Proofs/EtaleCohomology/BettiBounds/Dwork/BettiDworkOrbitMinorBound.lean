/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkPrimeEnvelope
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkOriginalFrobeniusTrace
import Mathlib.Tactic

/-! After a steps the logarithmic scale is log(q), q=p^a. Exterior
multilinearity retains this full factor even for arbitrarily large a. -/
@[expose] public noncomputable section
open Finset MvPowerSeries Filter IsUltrametricDist
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J : Type} [Fintype J] (p : ℕ) [Fact p.Prime]

theorem dworkOrbit_signedMinor_bound {D : ℕ} (hd : 0<D) (γ : PadicComplex p)
    (norm : ‖γ‖^(p-1)=(p:ℝ)⁻¹) (c : (J →₀ ℕ) → PadicComplex p) (unit : ∀ w,‖c w‖≤1)
    (s : Finset (J →₀ ℕ)) (deg : ∀ w∈s,dworkWeight w≤D) (a : ℕ) (T : Finset (J →₀ ℕ)) (x : ℝ) :
    ‖dworkSignedMinor (p^a) (dworkOrbitProduct p γ c s a) T‖*Real.exp (Real.log ((p:ℝ)^a)*x)^T.card≤
      Real.exp (Real.log ((p:ℝ)^a)*(dworkSimplexMass (Fintype.card J) (D*x)/D)) := by
  classical
  let ρ := dworkPrimeRadius p D
  let M := dworkSimplexMass (Fintype.card J) (D*x)/D
  let Y := Real.exp (Real.log p*x)
  let C := Real.exp (Real.log p*M)
  let F := dworkPrimeMultiplier p γ c s
  let G := dworkOrbitProduct p γ c s a
  let e (i : T) := i.val
  have hp := (Fact.out : p.Prime).one_lt
  have pos : 0<ρ := Real.exp_pos _
  have one : ρ<1 := dworkPrimeRadius_lt hp hd
  have sc : ‖γ‖=ρ^D := dworkPrimeRadius_parameter hd γ norm
  have hF (m) : DworkCoefficientBound ρ (F m) := dworkPrimeMultiplier_bound p
    (sc ▸ pow_lt_one₀ pos.le one hd.ne') c unit s D deg pos.le one.le sc.le m
  have h := dworkRowMinor_sequence hp.le F pos hF (Real.exp_pos (Real.log p*x))
    (Real.exp_pos (Real.log p*M)).le
    (fun (r : T → J →₀ ℕ) i ↦ dworkPrimeEnvelope_rows hp hd r i x) e e Subtype.val_injective a
  have row : dworkRowMinor e (fun j ↦ dworkFrobeniusSequence p F (monomial (e j) 1) a)=
      (Matrix.of fun i j : T ↦ dworkMatrixEntry (p^a) G (e i) (e j)).det := by
    unfold dworkRowMinor F
    simp_rw [dworkPrimeSteps_orbit,dworkFrobenius_basis]
    rfl
  rw [row] at h
  have weighted : ‖(Matrix.of fun i j : T ↦ dworkMatrixEntry (p^a) G (e i)
    (e j)).det‖*(Y^T.card)^a≤C^a := by
    apply le_of_mul_le_mul_right _ (show 0<ρ^(∑ i,dworkWeight (e i)) by positivity)
    simp only [Fintype.card_coe] at h
    convert h using 1 <;> ring
  change ‖dworkSignedMinor (p^a) G T‖*Real.exp (Real.log ((p:ℝ)^a)*x)^T.card≤Real.exp
    (Real.log ((p:ℝ)^a)*M)
  simp only [dworkSignedMinor,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  have law (y : ℝ) : Real.exp (Real.log ((p:ℝ)^a)*y)=Real.exp (Real.log p*y)^a := by
    rw [Real.log_pow,mul_assoc,Real.exp_natCast_mul]
  rw [law,law,←pow_mul, Nat.mul_comm a T.card,pow_mul]
  exact weighted

theorem dworkOrbit_fredholmCoeff_bound {D : ℕ} (hd : 0<D) (γ : PadicComplex p)
    (norm : ‖γ‖^(p-1)=(p:ℝ)⁻¹) (c : (J →₀ ℕ) → PadicComplex p) (unit : ∀ w,‖c w‖≤1)
    (s : Finset (J →₀ ℕ)) (deg : ∀ w∈s,dworkWeight w≤D) (a : ℕ) (large : 1<p^a) (k : ℕ) (x : ℝ) :
    ‖dworkFredholmCoeff (p^a) (dworkOrbitProduct p γ c s a) k‖*Real.exp (Real.log ((p:ℝ)^a)*x)^k≤
      Real.exp (Real.log ((p:ℝ)^a)*(dworkSimplexMass (Fintype.card J) (D*x)/D)) := by
  have sc := dworkPrimeRadius_parameter hd γ norm
  have small : ‖γ‖<1 := sc ▸ pow_lt_one₀ (Real.exp_pos _).le
    (dworkPrimeRadius_lt (Fact.out : p.Prime).one_lt hd) hd.ne'
  obtain ⟨ρ,hρ,sl,h⟩ := dworkOrbitProduct_decay p γ small c unit s a
  have bound : DworkCoefficientBound ρ (dworkOrbitProduct p γ c s a) :=
    DworkCoefficientBound.prod hρ.le _ _
    (fun w hw ↦ DworkCoefficientBound.prod hρ.le _ _ (fun i _ ↦ h w hw i))
  apply (le_div_iff₀ (by positivity : 0<Real.exp (Real.log ((p:ℝ)^a)*x)^k)).mp
  apply le_of_tendsto (dworkFredholmCoeff_summable large hρ sl bound k).hasSum.norm
  apply Eventually.of_forall
  intro U
  apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro T _
  split_ifs with card
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [←card]
    exact dworkOrbit_signedMinor_bound p hd γ norm c unit s deg a T x
  · rw [norm_zero]; positivity

end DimensionGrowth.BettiPhaseGraph
