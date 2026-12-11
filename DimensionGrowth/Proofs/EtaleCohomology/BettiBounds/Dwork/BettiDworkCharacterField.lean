/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkTorusCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFiniteTraceModel
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic

/-! A single cyclotomic number field and its ring of integers realize the
original character on every extension. At every complex embedding, counting
the torus points gives a common exponential bound on its positive traces. -/
@[expose] public noncomputable section
open Finset IntermediateField NumberField
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k J : Type} [Field k] [Fintype k] [Fintype J]

theorem dworkCharacter_integerModel (ψ : AddChar k ℂ) (nt : ψ≠1) (v : AlgebraicClosure ℚ →+* ℂ) :
    ∃ (E : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField E) (χ : AddChar k (𝓞 E)),
      ∀ x,v ((χ x:E):AlgebraicClosure ℚ)=ψ x := by
  let p := ringChar k
  letI : Fact p.Prime := ⟨CharP.char_is_prime k _⟩
  letI : Algebra (ZMod p) k := ZMod.algebra _ _
  obtain ⟨b,_,hb⟩ := ArtinSchreierInfinity.exists_trace_parameter (p:=p) ψ nt
  obtain ⟨z,prim,std⟩ := dworkStandardRoot p v
  let E := ℚ⟮z⟯
  letI : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  letI : NumberField E := {}
  let t : E := ⟨z,mem_adjoin_simple_self ℚ z⟩
  have root : IsPrimitiveRoot t p := IsPrimitiveRoot.of_map_of_injective (f:=E.val.toRingHom) prim E.val.injective
  let tO : 𝓞 E := ⟨t,root.isIntegral (Fact.out : p.Prime).pos⟩
  let w (x : k) := tO^(Algebra.trace (ZMod p) k (b*x)).val
  let inc := (v.comp E.val.toRingHom).comp (algebraMap (𝓞 E) E)
  have iv : Function.Injective inc := v.injective.comp (E.val.injective.comp RingOfIntegers.coe_injective)
  have eq (x : k) : inc (w x)=ψ x := (show v (z^_)=ψ x from (std _).trans (hb x).symm)
  refine ⟨E,inferInstance,⟨w,iv ?_,fun x y ↦ iv ?_⟩,eq⟩
  · rw [eq,ψ.map_zero_eq_one,map_one]
  · rw [eq,ψ.map_add_eq_mul,map_mul,eq,eq]

theorem dworkExtensionSum_map {R T : Type} [CommRing R] [CommRing T] (v : R →+* T)
    (χ : AddChar k R) (f : MvPolynomial J k) (n : ℕ) :
    v (dworkExtensionSum χ f n)=dworkExtensionSum (v.toMonoidHom.compAddChar χ) f n := by
  cases n with
  | zero => exact map_zero _
  | succ n => simp [dworkExtensionSum,dworkFieldSum,map_sum,Function.comp_def]

theorem dworkExtensionSum_complex (ψ : AddChar k ℂ) (f : MvPolynomial J k) (n : ℕ) :
    dworkExtensionSum ψ f n=torusExtensionTrace ψ f none n := by
  cases n with
  | zero => rfl
  | succ n => simp [dworkExtensionSum,dworkFieldSum,torusExtensionTrace,torusFieldPhaseSum]

theorem dworkExtensionSum_complex_bound (ψ : AddChar k ℂ) (f : MvPolynomial J k) (n : ℕ) :
    ‖dworkExtensionSum ψ f (n+1)‖≤((Fintype.card k:ℝ)^Fintype.card J)^(n+1) := by
  let p := ringChar k
  letI : Fact p.Prime := ⟨CharP.char_is_prime k _⟩
  let E := FiniteField.Extension k p (n+1)
  letI := Fintype.ofFinite E
  let term (x : J → Eˣ) := ψ (Algebra.trace k E (MvPolynomial.aeval (fun j ↦ (x j:E)) f))
  have h := norm_sum_le univ term
  simp only [term,AddChar.norm_apply,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  change ‖∑ x,term x‖≤_
  apply h.trans
  have size : Fintype.card E=Fintype.card k^(n+1) := by
    rw [Module.card_eq_pow_finrank (K:=k),FiniteField.finrank_extension k p _]
  have le : Fintype.card (J → Eˣ)≤(Fintype.card k^(n+1))^Fintype.card J := by
    rw [Fintype.card_fun,←size]
    exact Nat.pow_le_pow_left (Fintype.card_le_of_injective _ Units.val_injective) _
  rw [←pow_mul,Nat.mul_comm, pow_mul]
  exact_mod_cast le

end DimensionGrowth.BettiPhaseGraph
