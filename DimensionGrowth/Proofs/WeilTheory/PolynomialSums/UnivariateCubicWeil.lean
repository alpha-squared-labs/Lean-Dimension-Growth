/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPlaneCurves
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.CubicPhaseCharacteristicTwo
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.CubicPhaseQuadraticLift
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import Mathlib.Tactic

/-! The sharp bound for a one-variable cubic sum with a nontrivial additive
character over any finite field of characteristic prime to three. -/

public noncomputable section
open scoped Classical
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

/-- Iteration of the quadratic lift removes the characteristic-dependent
constant in the initial Artin–Schreier bound. -/
theorem cubicCharacterSum_odd (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (p3 : ringChar k≠3) (a b c d : k) (na : a≠0) :
    ‖cubicCharacterSum ψ a b c d‖ ≤ 2*Real.sqrt (residueSize k) := by
  let p := ringChar k
  have prime := CharP.char_is_prime k p
  have nd : ¬p∣3 := fun hp ↦ p3 ((Nat.dvd_prime_two_le Nat.prime_three prime.two_le).mp hp)
  obtain ⟨C,weak⟩ := polynomialPhase_fixedCharacteristic p 3 prime nd
  let V := {v : ℝ | ∃ (L : Type) (_ : Field L) (_ : Fintype L) (χ : AddChar L ℂ) (a b c d : L),
    ringChar L=p ∧ χ≠1 ∧ a≠0 ∧ v=‖cubicCharacterSum χ a b c d‖/Real.sqrt (residueSize L)}
  let value := ‖cubicCharacterSum ψ a b c d‖/Real.sqrt (residueSize k)
  have member : value∈V := ⟨k,inferInstance,inferInstance,ψ,a,b,c,d,rfl,nt,na,rfl⟩
  have pos (L : Type) [Field L] [Fintype L] : 0<Real.sqrt (residueSize L) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have bounded : BddAbove V := by
    refine ⟨C,?_⟩
    rintro _ ⟨L,_,_,χ,A,B,D,H,ch,nχ,nA,rfl⟩
    apply (div_le_iff₀ (pos L)).mpr
    have estimate := weak L ch χ nχ _ (cubicValue_polynomial_degree A B D H nA)
    simpa only [cubicCharacterSum,cubicValue,map_add,map_mul,map_pow,eval_C,eval_X] using estimate
  have squared : ∀ v∈V, v^2≤2+sSup V := by
    rintro _ ⟨L,_,_,χ,A,B,D,H,ch,nχ,nA,rfl⟩
    have three : (3:L)≠0 := by
      let _ : CharP L p := ch ▸ ringChar.charP L
      exact fun h ↦ nd ((CharP.cast_eq_zero_iff L p 3).mp (by exact_mod_cast h))
    obtain ⟨E,_,_,η,A',B',D',H',ext,size,nη,nA',lift⟩ :=
      cubicCharacterSum_quadraticLift L χ nχ (ch ▸ odd) three A B D H nA
    have next : ‖cubicCharacterSum η A' B' D' H'‖/Real.sqrt (residueSize E)∈V :=
      ⟨E,inferInstance,inferInstance,η,A',B',D',H',ext.trans ch,nη,nA',rfl⟩
    have high := le_csSup bounded next
    rw [show Real.sqrt (residueSize E)=(Fintype.card L:ℝ) by
      simp only [residueSize,size,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]] at high
    exact (quadraticLift_norm (Fintype.card_pos (α:=L)) lift.le).trans (add_le_add le_rfl high)
  exact (div_le_iff₀ (pos k)).mp (quadraticLift_sup_bound member
    (div_nonneg (norm_nonneg _) (pos k).le) bounded squared)

/-- The exact field-independent estimate for any ordinary cubic in scalar coordinates. -/
theorem cubicCharacterSum_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (p3 : ringChar k≠3)
    (a b c d : k) (na : a≠0) : ‖cubicCharacterSum ψ a b c d‖ ≤ 2*Real.sqrt (residueSize k) := by
  by_cases two : ringChar k=2
  · exact cubicCharacterSum_charTwo ψ nt two a b c d na
  · exact cubicCharacterSum_odd ψ nt two p3 a b c d na

/-- The one-variable, degree-three case of WEIL1 over every finite
field in its stated prime-to-degree range. -/
theorem univariateCubic_phase_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (p3 : ringChar k≠3)
    (F : Poly k 1) (degree : F.totalDegree=3) :
    ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖ ≤ 2*Real.sqrt (residueSize k) := by
  obtain ⟨a,b,c,d,na,rfl⟩ := univariateCubic_coefficients F degree
  rw [cubicCharacterSum_rewrite]
  exact cubicCharacterSum_bound ψ nt p3 a b c d na

end DimensionGrowth
