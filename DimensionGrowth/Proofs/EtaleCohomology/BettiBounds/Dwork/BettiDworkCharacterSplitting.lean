/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTeichmullerLift
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseOrbitTrace
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-! The Artin–Hasse splitting identity for the actual field trace of
an arbitrary finite field of characteristic p. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

private theorem orbitRotate {K : Type} [Monoid K] (p e : ℕ) (t : K) (last : t^(p^e)=t) :
    ∀ i : Fin e,t^(p^((finRotate e i).val))=(t^(p^i.val))^p := by
  cases e with
  | zero => intro i; exact i.elim0
  | succ n =>
    intro i
    by_cases hi : i=Fin.last n
    · subst i
      simpa [finRotate_last,←pow_mul,←pow_succ] using last.symm
    · rw [coe_finRotate_of_ne_last hi,pow_succ,pow_mul]

/-- Character identity used in (2.9) for one finite-field value, including zero and all
extension degrees. The residue embedding can be chosen compatibly with a base field. -/
theorem dworkCharacter_splitting {F : Type} [Field F] [Fintype F] (p : ℕ) [Fact p.Prime]
    [CharP F p] [Algebra (ZMod p) F] (j : F →+* dworkResidue p)
    (x : F) (γ ζ : PadicComplex p) (prim : IsPrimitiveRoot ζ p)
    (small : ‖γ‖<1) (val : artinHasseValue p γ=ζ) :
    (∏ i : Fin (Module.finrank (ZMod p) F),artinHasseValue p
      (γ*(dworkTeichLift p j x:PadicComplex p)^(p^i.val))) =
      ζ^(Algebra.trace (ZMod p) F x).val := by
  let e := Module.finrank (ZMod p) F
  let t := dworkTeichLift p j x
  let U (i : Fin e) : dworkIntegers p := t^(p^i.val)
  let u (i : Fin e) := (U i:PadicComplex p)
  have bounded (i : Fin e) : ‖u i‖≤1 := (U i).property
  have card : p^e=Fintype.card F := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K:=ZMod p) (V:=F)).symm
  have periodic : (t:PadicComplex p)^(p^e)=t := by
    rw [card]
    exact congrArg Subtype.val (dworkTeichLift_pow p j x)
  obtain ⟨n,hn,eqn,congr⟩ := artinHasseValue_orbit_trace p u bounded (finRotate e)
    (orbitRotate p e _ periodic) γ ζ prim small val
  let r := IsLocalRing.residue (dworkIntegers p)
  have red : r (∑ i,U i)=(n:dworkResidue p) := by
    rw [←map_natCast r n,←sub_eq_zero,←map_sub,dworkResidue_zero_iff]
    let v := (dworkIntegers p).toSubring.subtype
    change ‖v ((∑ i,U i)-(n:dworkIntegers p))‖<1
    rw [map_sub,map_sum,map_natCast]
    exact congr
  have trace : (∑ i : Fin e,r (U i))=j (algebraMap (ZMod p) F (Algebra.trace (ZMod p) F x)) := by
    simp only [U,t,r,map_pow,dworkTeichLift_reduction]
    rw [FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_zmod,map_sum,Finset.sum_range]
    simp only [map_pow]
    rfl
  have trEq : Algebra.trace (ZMod p) F x=(n:ZMod p) := by
    apply (j.comp (algebraMap (ZMod p) F)).injective
    rw [map_natCast]
    change j (algebraMap (ZMod p) F (Algebra.trace (ZMod p) F x))=_
    rw [←trace,←map_sum,red]
  rw [trEq,ZMod.val_natCast,Nat.mod_eq_of_lt hn]
  exact eqn

end DimensionGrowth.BettiPhaseGraph
