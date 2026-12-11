/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiCoordinateTorusTrace
import TauCeti.Algebra.MvPolynomial.Degrees

/-! A coordinate quadratic cover eliminates the Kummer factor in the
extension traces. The substitution doubles the degree at most. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k : Type} [Field k] {d : ℕ}

def squareCoordinate (j : Fin d) (f : Poly k d) : Poly k d :=
  aeval (fun i ↦ if i=j then (X i)^2 else X i) f

theorem squareCoordinate_degree (j : Fin d) (f : Poly k d) :
    (squareCoordinate j f).totalDegree ≤ f.totalDegree*2 := by
  apply totalDegree_aeval_le (D:=2) f
  intro i _
  split_ifs
  · exact (totalDegree_pow _ _).trans (by simp)
  · simp

private theorem square_weight {E : Type} [Field E] [Fintype E] (odd : ringChar E≠2) (g : E → ℂ) :
    (∑ x,g (x^2))=∑ y,((quadraticChar E y:ℂ)+1)*g y := by
  rw [←sum_fiberwise' univ (fun x : E ↦ x^2) g]
  apply sum_congr rfl
  intro y _
  have card : ((univ.filter (fun x : E ↦ x^2=y)).card : ℤ)=quadraticChar E y+1 := by
    simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd y
  rw [sum_const,nsmul_eq_mul]
  congr 1
  exact_mod_cast card

private theorem square_grid {E : Type} [Field E] [Fintype E] (odd : ringChar E≠2)
    (j : Fin d) (weight : (Fin d → E) → ℂ) :
    (∑ x : Fin d → E, weight (fun i ↦ if i=j then (x i)^2 else x i))=
      ∑ x,((quadraticChar E (x j):ℂ)+1)*weight x := by
  let e := Equiv.funSplitAt j E
  rw [← e.symm.sum_comp,← e.symm.sum_comp (fun x ↦ ((quadraticChar E (x j):ℂ)+1)*weight x)]
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro y _
  have square (t : E) : (fun i ↦ if i=j then (e.symm (t,y) i)^2 else e.symm (t,y) i)=e.symm (t^2,y) := by
    apply e.injective
    apply Prod.ext
    · change (if j=j then _ else _) = _
      simp [e]
    · funext i
      change (if i.val=j then _ else _) = _
      simp [e,i.property]
  change (∑ t : E,weight (fun i ↦ if i=j then (e.symm (t,y) i)^2 else e.symm (t,y) i))=_
  simp_rw [square]
  refine (square_weight odd (fun t ↦ weight (e.symm (t,y)))).trans ?_
  apply sum_congr rfl
  intro t _
  simp [e]

theorem squareCoordinate_fieldTrace (ψ : AddChar k ℂ) (j : Fin d) (f : Poly k d)
    (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E] (odd : ringChar E≠2) :
    affineFieldPhaseSum ψ (squareCoordinate j f) none E=
      affineFieldPhaseSum ψ f (some j) E + affineFieldPhaseSum ψ f none E := by
  let w (x : Fin d → E) := ψ (Algebra.trace k E (aeval x f))
  have ev (x : Fin d → E) : aeval x (squareCoordinate j f)=aeval (fun i ↦ if i=j then (x i)^2 else x i) f := by
    unfold squareCoordinate
    rw [comp_aeval_apply]
    apply congrArg (fun z : Fin d → E ↦ aeval z f)
    funext i
    split_ifs <;> simp_all
  change (∑ x : Fin d → E,ψ (Algebra.trace k E (aeval x (squareCoordinate j f)))*1)=
    (∑ x : Fin d → E,w x*(quadraticChar E (x j):ℂ))+∑ x : Fin d → E,w x*1
  simp only [ev,mul_one]
  rw [←sum_add_distrib]
  refine (square_grid odd j w).trans ?_
  apply sum_congr rfl
  intro x _
  ring

theorem squareCoordinate_extensionTrace [Fintype k] (ψ : AddChar k ℂ) (odd : ringChar k≠2) (j : Fin d) (f : Poly k d) :
    affineExtensionTrace ψ f (some j)=affineExtensionTrace ψ (squareCoordinate j f) none-affineExtensionTrace ψ f none := by
  funext n
  cases n with
  | zero => simp [affineExtensionTrace]
  | succ n =>
    let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    let E := FiniteField.Extension k (ringChar k) (n+1)
    let := Fintype.ofFinite E
    exact eq_sub_of_add_eq (squareCoordinate_fieldTrace ψ j f E ((Algebra.ringChar_eq k E) ▸ odd)).symm

theorem PhaseEulerDegreeBound.sub {S T : ℕ → ℂ} {a b : ℕ}
    (s : PhaseEulerDegreeBound S a) (t : PhaseEulerDegreeBound T b) :
    PhaseEulerDegreeBound (S-T) (a+b) := by
  obtain ⟨P,Q,h,deg⟩ := t
  have neg : PhaseEulerDegreeBound (-T) b := ⟨Q,P,h.neg,by rw [←Int.natAbs_neg,neg_sub]; exact deg⟩
  simpa only [sub_eq_add_neg] using s.add neg

end DimensionGrowth.BettiPhaseGraph
