/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkOriginalFredholm
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkIntegratedSlopes
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkBaseDiscBound
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkTorusInput
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiLineEulerDegree
import Mathlib.Tactic

/-! Only the spectrum of the actual p-adic Frobenius operator needs to
be determined. Its relation to the original complex character is proved
using the same algebraic sums at all positive extension degrees. -/
@[expose] public noncomputable section
open Finset Polynomial Filter MvPowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

def DworkAlgebraicSpectrum {J : Type} {p : ℕ} [Fact p.Prime] (q d : ℕ)
    (u : AlgebraicClosure ℚ →+* PadicComplex p) (G : MvPowerSeries J (PadicComplex p)) : Prop :=
  ∃ (r t : ℕ) (a : Fin r → (AlgebraicClosure ℚ)ˣ) (b : Fin t → (AlgebraicClosure ℚ)ˣ),
    (dworkDelta (q:PadicComplex p))^[d] (PowerSeries.mk (dworkFredholmCoeff q G))*
      dworkRootFactors (fun i ↦ u (b i))=dworkRootFactors (fun i ↦ u (a i))

def NonseparatedDworkSpectrum (d : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k],let p := ringChar k
    letI : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    letI : Algebra (ZMod p) k := ZMod.algebra _ _
    ∀ D,0<D → D<p → p≠2 → ∀ (J : Type) [Fintype J],Fintype.card J=d →
      ∀ f : MvPolynomial J k,f.totalDegree≤D →
      (¬∃ g : J → Poly k 1,(∀ i,(g i).totalDegree≤D) ∧ f=separatedPhase g) →
      ∀ (j : k →+* dworkResidue p) (v : AlgebraicClosure ℚ →+* PadicComplex p) (b : k),b≠0 →
        ∀ γ : PadicComplex p,‖γ‖^(p-1)=(p:ℝ)⁻¹ → IsPrimitiveRoot (artinHasseValue p γ) p →
          DworkAlgebraicSpectrum (Fintype.card k) d v (dworkBaseMultiplier p j b γ f)

private theorem modesDenominator {I : Type} (s : Finset I) (z : I → ℂ) :
    HasRationalPhaseL (∑ i∈s,fun n : ℕ ↦ z i^n) 1 (∏ i∈s,(1-Polynomial.C (z i)*Polynomial.X)) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact ⟨by simp,by simp,by ext; simp [phaseTraceSeries]⟩
  | insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    simpa only [one_mul] using (linearDenominator (z i) (fun n : ℕ ↦ z i^n) (fun _ ↦ rfl)).add ih

private theorem rootModes {r t : ℕ} (v : AlgebraicClosure ℚ →+* ℂ) (a : Fin r → (AlgebraicClosure ℚ)ˣ)
    (b : Fin t → (AlgebraicClosure ℚ)ˣ) (S : ℕ → ℂ)
    (same : ∀ n,S (n+1)=(∑ i,v (b i)^(n+1))-(∑ i,v (a i)^(n+1))) :
    HasRationalPhaseL S (torusRootPolynomial v a) (torusRootPolynomial v b) := by
  have h := (modesDenominator univ (fun i ↦ v (b i))).add (modesDenominator univ (fun i ↦ v (a i))).neg
  simp only [one_mul,mul_one] at h
  apply h.congr_pos
  intro n
  simpa only [Pi.add_apply,Pi.neg_apply,Finset.sum_apply,←sub_eq_add_neg] using (same n).symm

/-- A factorization of the determinant associated to the given character gives
the complex Euler factors and the uniform integrated slope bound together. -/
theorem dworkTorus_comparison_of_spectrum {k J : Type} [Field k] [Fintype k] [Fintype J]
    (d : ℕ) (card : Fintype.card J=d) (ψ : AddChar k ℂ) (f : MvPolynomial J k) {D : ℕ}
    (pos : 0<D) (fd : f.totalDegree≤D) [Fact (ringChar k).Prime] [Algebra (ZMod (ringChar k)) k]
    (j : k →+* dworkResidue (ringChar k)) (v : AlgebraicClosure ℚ →+* ℂ)
    (u : AlgebraicClosure ℚ →+* PadicComplex (ringChar k)) (b : k) (γ : PadicComplex (ringChar k))
    (norm : ‖γ‖^(ringChar k-1)=(ringChar k:ℝ)⁻¹) (A : ℕ → AlgebraicClosure ℚ)
    (hv : ∀ n,v (A (n+1))=torusExtensionTrace ψ f none (n+1))
    (det : (dworkDelta (Fintype.card k:PadicComplex (ringChar k)))^[Fintype.card J]
      (PowerSeries.mk (dworkFredholmCoeff (Fintype.card k) (dworkBaseMultiplier (ringChar k) j b γ f)))=
        dworkTraceL (fun n ↦ if Even (Fintype.card J) then -u (A n) else u (A n)))
    (spec : DworkAlgebraicSpectrum (Fintype.card k) d u (dworkBaseMultiplier (ringChar k) j b γ f)) :
    ToricFredholmComparison (torusExtensionTrace ψ f none) (ringChar k) (Fintype.card k) d D := by
  let p := ringChar k
  obtain ⟨r,t,a,b',factorization⟩ := spec
  let q := Fintype.card k
  let G := dworkBaseMultiplier p j b γ f
  have qpos : 1<(q:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=k)
  have sign := Real.log_pos qpos
  have size := dworkFieldCard_norm k p
  obtain ⟨ρ,hρ,small,bound⟩ := dworkBaseMultiplier_decay p j b γ norm f
  have normEq := dworkFredholm_integratedSlopes (Fintype.one_lt_card (α:=k)) hρ small bound
    (by exact_mod_cast Fintype.card_ne_zero (α:=k) : (q:PadicComplex p)≠0) sign size d _ _
    (fun i ↦ (map_ne_zero u).mpr (a i).ne_zero) (fun i ↦ (map_ne_zero u).mpr (b' i).ne_zero) factorization
  have contract : ‖(q:PadicComplex p)‖≤1 := by rw [size,Real.exp_le_one_iff]; linarith
  obtain ⟨_,positive,_⟩ := dworkFredholm_gaussProfile (Fintype.one_lt_card (α:=k)) hρ small bound contract sign
  refine ⟨v,u,r,t,a,b',rootModes v a b' _ ?_,?_⟩
  swap
  · refine ⟨0,Filter.Eventually.of_forall (fun n ↦ ?_)⟩
    have upper := dworkBaseDisc_upper p pos j b γ norm f fd n
    simp only [card,sub_zero]
    rw [card] at upper
    exact (congrFun normEq (n:ℤ)) ▸ And.intro (positive (n:ℤ)) upper
  rw [card] at det
  rw [det] at factorization
  have modes := (dworkTraceL_rational_iff _ _ _).mp factorization
  intro n
  have eqn := modes n
  let X := (∑ i,(b' i:AlgebraicClosure ℚ)^(n+1))-(∑ i,(a i:AlgebraicClosure ℚ)^(n+1))
  have lift : (if Even d then -A (n+1) else A (n+1))=X := by
    apply u.injective
    simpa [X,apply_ite u,map_sum] using eqn
  have c := congrArg v lift
  change (if Even d then -torusExtensionTrace ψ f none else torusExtensionTrace ψ f none) (n+1)=_
  split_ifs with even
  · simpa [even,X,hv,map_sum] using c
  · simpa [even,X,hv,map_sum] using c


theorem nonseparatedFredholm_of_dworkSpectrum (d : ℕ) (spec : NonseparatedDworkSpectrum d) :
    NonseparatedToricFredholm d := by
  intro k _ _ ψ nt odd D pos deg J _ card f fd mixed
  let p := ringChar k
  letI : Fact p.Prime := ⟨CharP.char_is_prime k _⟩
  letI : Algebra (ZMod p) k := ZMod.algebra _ _
  let v := (IsAlgClosed.lift (R:=ℚ) (S:=AlgebraicClosure ℚ) (M:=ℂ)).toRingHom
  let u := (IsAlgClosed.lift (R:=ℚ) (S:=AlgebraicClosure ℚ) (M:=PadicComplex p)).toRingHom
  let j := dworkResidueEmbedding k p
  obtain ⟨b,γ,bn,norm,primitive,tr⟩ := dworkTorus_fredholm (J:=J) ψ nt v u j
  obtain ⟨r,t,a,b',factorization⟩ := spec k D pos deg odd J card f fd mixed j u b bn γ norm primitive
  obtain ⟨A,hv,det⟩ := tr f
  exact dworkTorus_comparison_of_spectrum d card ψ f pos fd j v u b γ norm A hv det ⟨r,t,a,b',factorization⟩

end DimensionGrowth.BettiPhaseGraph
