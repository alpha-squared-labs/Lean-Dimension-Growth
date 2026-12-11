/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkCharacterSplitting
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiCoordinateTorusTrace
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierTraceDescent
import Mathlib.Tactic

/-! The given complex character and the p-adic splitting function compute
the same algebraic torus sum in every finite extension of the base field. -/
@[expose] public noncomputable section
open Finset Polynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem dworkStandardRoot (p : ℕ) [Fact p.Prime] (v : AlgebraicClosure ℚ →+* ℂ) :
    ∃ z : AlgebraicClosure ℚ,IsPrimitiveRoot z p ∧ ∀ a : ZMod p,v (z^a.val)=ZMod.stdAddChar a := by
  let η := ZMod.stdAddChar (N:=p)
  have pow : η 1^p=1 := by rw [←η.map_nsmul_eq_pow,nsmul_one,ZMod.natCast_self,η.map_zero_eq_one]
  have ne : η 1≠1 := by
    intro h
    exact one_ne_zero (ZMod.injective_stdAddChar (h.trans η.map_zero_eq_one.symm))
  have prim := IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime pow ne)
  let f : (AlgebraicClosure ℚ)[X] := X^p-1
  have nz : f.map v≠0 := by simpa [f] using (monic_X_pow_sub_one (R:=ℂ) (Fact.out : p.Prime).ne_zero).ne_zero
  have mem : η 1∈(f.map v).roots := (mem_roots nz).mpr (by simp [f,IsRoot,pow])
  rw [(IsAlgClosed.splits f).roots_map v,Multiset.mem_map] at mem
  obtain ⟨z,_,eq⟩ := mem
  refine ⟨z,IsPrimitiveRoot.of_map_of_injective (eq ▸ prim) v.injective,?_⟩
  intro a
  rw [map_pow,eq,←η.map_nsmul_eq_pow,nsmul_one,ZMod.natCast_zmod_val]

variable {k : Type} [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]

/-- One parameter and one algebraic lift of the additive character work
simultaneously in all extension fields. -/
theorem dworkTorus_character_realizations (ψ : AddChar k ℂ) (nt : ψ≠1)
    (v : AlgebraicClosure ℚ →+* ℂ) (u : AlgebraicClosure ℚ →+* PadicComplex p) :
    ∃ (b : k) (z : AlgebraicClosure ℚ) (γ : PadicComplex p), b≠0 ∧ IsPrimitiveRoot z p ∧
      ‖γ‖^(p-1)=(p:ℝ)⁻¹ ∧ IsPrimitiveRoot (artinHasseValue p γ) p ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra k F]
      [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F] [CharP F p],
      ∀ (j : F →+* dworkResidue p) (a : F),
        let y := algebraMap k F b*a
        let t := z^(Algebra.trace (ZMod p) F y).val
        v t=ψ (Algebra.trace k F a) ∧ u t=∏ i : Fin (Module.finrank (ZMod p) F),
          artinHasseValue p (γ*(dworkTeichLift p j y:PadicComplex p)^(p^i.val)) := by
  obtain ⟨b,bn,bval⟩ := ArtinSchreierInfinity.exists_trace_parameter (p:=p) ψ nt
  obtain ⟨z,prim,eval⟩ := dworkStandardRoot p v
  have pu : IsPrimitiveRoot (u z) p := prim.map_of_injective u.injective
  obtain ⟨γ,sp,_,small,norm⟩ := exists_artinHasseParameter p pu
  refine ⟨b,z,γ,bn,prim,norm,sp ▸ pu,?_⟩
  intro F _ _ _ _ _ _ j a
  dsimp only
  constructor
  · rw [eval,bval,←Algebra.trace_trace (S:=k)]
    congr 2
    simpa only [Algebra.smul_def,Algebra.algebraMap_self_apply] using (Algebra.trace k F).map_smul b a
  · rw [map_pow]
    exact (dworkCharacter_splitting p j _ γ (u z) pu small sp).symm

end DimensionGrowth.BettiPhaseGraph
