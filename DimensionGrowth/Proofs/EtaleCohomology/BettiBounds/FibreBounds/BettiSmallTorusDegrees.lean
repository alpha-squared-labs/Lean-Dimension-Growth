/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTorusEulerReduction
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiLineEulerDegree
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil

/-! The empty coordinate torus has one point. On a coordinate line, removal
of the origin multiplies the additive L-function by its linear Euler factor. -/
@[expose] public noncomputable section
open Polynomial Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

private theorem character_nonzero {k : Type} [Field k] [Fintype k] (ψ : AddChar k ℂ) (c : k) : ψ c≠0 := by
  intro zero
  simpa only [zero,norm_zero,zero_ne_one] using AddChar.norm_apply ψ c

private def pointFactor (z : ℂ) : ℂ[X] := 1-C z*Polynomial.X

private theorem pointFactor_degree (z : ℂ) (nz : z≠0) : (pointFactor z).natDegree=1 := by
  have deg : (C z*Polynomial.X).natDegree=1 := by simpa using natDegree_C_mul_X_pow 1 z nz
  rw [pointFactor,natDegree_sub_eq_right_of_natDegree_lt (by simp [deg] : (1:ℂ[X]).natDegree<(C z*Polynomial.X).natDegree),deg]

theorem pointTorus_eulerDegree : TorusEulerDegrees 0 := by
  intro k _ _ ψ _ _ D _ J _ card f u _
  let : IsEmpty J := Fintype.card_eq_zero_iff.mp card
  cases u with
  | some j => exact isEmptyElim j
  | none =>
    let c := f.coeff 0
    have fc : f=MvPolynomial.C c := f.eq_C_of_isEmpty
    have val (n : ℕ) : torusExtensionTrace ψ f none (n+1)=(ψ c)^(n+1) := by
      let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
      let E := FiniteField.Extension k (ringChar k) (n+1)
      let := Fintype.ofFinite E
      change torusFieldPhaseSum ψ f none E=_
      simp [torusFieldPhaseSum,fc,
        show Module.finrank k E=n+1 from FiniteField.finrank_extension k (ringChar k) _,
        -nsmul_eq_mul,ψ.map_nsmul_eq_pow]
    refine ⟨1,pointFactor (ψ c),linearDenominator _ _ val,?_⟩
    rw [pointFactor_degree _ (character_nonzero ψ c)]
    simp

private theorem unitsSum {E : Type} [Field E] [Fintype E] (g : E → ℂ) :
    ∑ x : Eˣ,g x= (∑ x : E,g x)-g 0 := by
  have eq : ∑ x : Eˣ,g x=∑ x ∈ univ.erase (0:E),g x := by
    apply sum_bij' (fun (x:Eˣ) _ ↦ (x:E)) (fun x hx ↦ Units.mk0 x (mem_erase.mp hx).1)
      (fun x _ ↦ mem_erase.mpr ⟨x.ne_zero,mem_univ _⟩) (fun _ _ ↦ mem_univ _)
    · intro a _; ext; rfl
    · intros; rfl
    · intros; rfl
  rw [eq,eq_sub_iff_add_eq]
  exact sum_erase_add _ _ (mem_univ _)

private theorem lineTorus_field {k J : Type} [Field k] [Unique J] [Fintype J]
    (ψ : AddChar k ℂ) (f : MvPolynomial J k) (u : Option J) (E : Type)
    [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E] :
    let g := (MvPolynomial.uniqueAlgEquiv k J) f
    let t := fun x : E ↦ ψ (Algebra.trace k E (aeval x g)) * (if u.isSome then (quadraticChar E x:ℂ) else 1)
    torusFieldPhaseSum ψ f u E= (∑ x : E,t x)-t 0 := by
  intro g t
  rw [←unitsSum]
  apply Fintype.sum_equiv (Equiv.funUnique J Eˣ)
  intro x
  have val := MvPolynomial.eval₂_uniqueAlgEquiv (R:=k) (φ:=algebraMap k E) (f:=f) (a:=fun j ↦ (x j:E))
  cases u with
  | none => exact congrArg (fun y ↦ ψ (Algebra.trace k E y)*1) val.symm
  | some j =>
    rw [Subsingleton.elim j (default:J)]
    exact congrArg (fun y ↦ ψ (Algebra.trace k E y)*(quadraticChar E (x default):ℂ)) val.symm

private theorem univariateDegree {k J : Type} [Field k] [Unique J] (f : MvPolynomial J k) :
    ((MvPolynomial.uniqueAlgEquiv k J) f).natDegree≤f.totalDegree := by
  let e : J ≃ Fin 1 := Equiv.ofUnique J (Fin 1)
  let f' := MvPolynomial.rename e f
  have same : (MvPolynomial.uniqueAlgEquiv k (Fin 1)) f'=(MvPolynomial.uniqueAlgEquiv k J) f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [f']
    | add f g hf hg => simpa [f',map_add] using congrArg₂ (·+·) hf hg
    | mul_X f i ih => simpa [f',map_mul] using ih
  let g := (MvPolynomial.uniqueAlgEquiv k (Fin 1)) f'
  have deg : g.natDegree=f'.totalDegree := by
    simpa only [g,AlgEquiv.symm_apply_apply] using (scalarPolynomial_degree g).symm
  rw [←same,show ((MvPolynomial.uniqueAlgEquiv k (Fin 1)) f').natDegree=f'.totalDegree from deg]
  exact MvPolynomial.totalDegree_rename_le e f

theorem lineTorus_eulerDegree : TorusEulerDegrees 1 := by
  intro k _ _ ψ nt odd D large J _ card f u degree
  let := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp card)
  let g := (MvPolynomial.uniqueAlgEquiv k J) f
  have deg : g.natDegree≤D := (univariateDegree f).trans degree
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  cases u with
  | some j =>
    let χ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
    have chi : χ≠1 := (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=ℂ))).mpr (quadraticChar_ne_one odd)
    apply PhaseEulerDegreeBound.congr_pos (mixedLine_eulerDegree ψ χ chi g)
    · intro n
      let E := FiniteField.Extension k (ringChar k) (n+1)
      let := Fintype.ofFinite E
      change _=torusFieldPhaseSum ψ f (some j) E
      rw [lineTorus_field]
      simpa [g,χ,show Module.finrank k E=n+1 from FiniteField.finrank_extension k (ringChar k) _] using
        mixedLine_quadraticTrace E odd ψ g
    · simpa using deg.trans (Nat.le_add_right D 2)
  | none =>
    let S := phaseClosedPointCoeff (polynomialPhaseWeight ψ g)
    let a := ψ (g.coeff 0)
    let T (n : ℕ) := a^n
    have point : HasRationalPhaseL T 1 (pointFactor a) := linearDenominator _ _ (fun _ ↦ rfl)
    have equation (n) : (S+ -T) (n+1)=torusExtensionTrace ψ f none (n+1) := by
      let E := FiniteField.Extension k (ringChar k) (n+1)
      let := Fintype.ofFinite E
      have rank : Module.finrank k E=n+1 := FiniteField.finrank_extension k (ringChar k) _
      change S (n+1)+ -a^(n+1)=torusFieldPhaseSum ψ f none E
      rw [lineTorus_field,show S (n+1)=_ from rank ▸ polynomialPhase_closedPointTrace E ψ g]
      have atZero : aeval (0:E) g=algebraMap k E (g.coeff 0) := (coeff_zero_eq_aeval_zero' g).symm
      change _ + -a^(n+1)=(∑ x : E,ψ (Algebra.trace k E (aeval x g))*1)-ψ (Algebra.trace k E (aeval (0:E) g))*1
      simp only [atZero,mul_one,Algebra.trace_algebraMap,rank,ψ.map_nsmul_eq_pow,sub_eq_add_neg,a]
    have da := pointFactor_degree a (character_nonzero ψ _)
    by_cases zero : g.natDegree=0
    · have gc : g=C (g.coeff 0) := eq_C_of_natDegree_eq_zero zero
      have ha : HasRationalPhaseL S 1 (pointFactor ((Fintype.card k:ℂ)*a)) := by
        have eqS : S=phaseClosedPointCoeff (polynomialPhaseWeight ψ (C (g.coeff 0))) :=
          congrArg (fun p ↦ phaseClosedPointCoeff (polynomialPhaseWeight ψ p)) gc
        rw [eqS]; exact constantLine_rationalL ψ (g.coeff 0)
      have db := pointFactor_degree ((Fintype.card k:ℂ)*a) (mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) (character_nonzero ψ _))
      exact ⟨_,_,(ha.add point.neg).congr_pos equation,by simp [da,db]⟩
    · have good : (g.natDegree:k)≠0 := fun h ↦
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero zero) (deg.trans_lt large)) ((CharP.cast_eq_zero_iff k _ _).mp h)
      have rat := (additiveLine_rationalL ψ nt g good).add point.neg
      refine ⟨_,_,rat.congr_pos equation,?_⟩
      have cap := polynomialPhaseL_degree ψ g
      simp only [mul_one,natDegree_one,Nat.cast_zero,sub_zero,Int.natAbs_natCast,
        Option.isSome_none,Bool.false_eq_true,ite_false,pow_one]
      exact (natDegree_mul_le ..).trans (by rw [da]; omega)

end DimensionGrowth.BettiPhaseGraph
