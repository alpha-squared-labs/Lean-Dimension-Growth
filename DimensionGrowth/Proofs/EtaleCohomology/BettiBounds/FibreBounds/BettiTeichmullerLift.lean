/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiPadicComplexResidue
import Mathlib.Tactic

/-! A multiplicative system of Teichmüller lifts for any finite field,
relative to an embedding of its residue values. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.BettiPhaseGraph
variable {F : Type} [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]

theorem dworkTeichLift_unique (j : F →+* dworkResidue p) (x : F) :
    ∃! y : dworkIntegers p,y^(Fintype.card F)=y ∧ IsLocalRing.residue _ y=j x := by
  let f : (dworkIntegers p)[X] := X^Fintype.card F-X
  let r := IsLocalRing.residue (dworkIntegers p)
  have lt : 1<Fintype.card F := Fintype.one_lt_card
  have fm : f.Monic := (monic_X.pow _).sub_of_left (by simpa using lt)
  have mapped : f.map r=X^Fintype.card F-X := by simp [f]
  have divides : p∣Fintype.card F := (CharP.cast_eq_zero_iff F p _).mp (Nat.cast_card_eq_zero F)
  have sep : (f.map r).Separable := mapped ▸ galois_poly_separable p _ divides
  have zero : (f.map r).IsRoot (j x) := by simp [mapped,IsRoot,←map_pow,FiniteField.pow_card]
  obtain ⟨y,⟨hy,red⟩,uniq⟩ := dworkResidue_simpleLift p f fm sep (j x) zero
  refine ⟨y,⟨by simpa [f,IsRoot,sub_eq_zero] using hy,red⟩,?_⟩
  intro z hz
  exact uniq z ⟨by simpa [f,IsRoot,sub_eq_zero] using hz.1,hz.2⟩

def dworkTeichLift (j : F →+* dworkResidue p) (x : F) : dworkIntegers p :=
  (dworkTeichLift_unique p j x).exists.choose

theorem dworkTeichLift_pow (j : F →+* dworkResidue p) (x : F) :
    (dworkTeichLift p j x)^(Fintype.card F)=dworkTeichLift p j x :=
  (dworkTeichLift_unique p j x).exists.choose_spec.1

theorem dworkTeichLift_reduction (j : F →+* dworkResidue p) (x : F) :
    IsLocalRing.residue _ (dworkTeichLift p j x)=j x :=
  (dworkTeichLift_unique p j x).exists.choose_spec.2

def dworkTeichHom (j : F →+* dworkResidue p) : F →*₀ dworkIntegers p where
  toFun := dworkTeichLift p j
  map_zero' := (dworkTeichLift_unique p j 0).unique (dworkTeichLift_unique p j 0).exists.choose_spec
    ⟨by simp [Fintype.card_ne_zero],by simp⟩
  map_one' := (dworkTeichLift_unique p j 1).unique (dworkTeichLift_unique p j 1).exists.choose_spec (by simp)
  map_mul' x y := by
    apply (dworkTeichLift_unique p j (x*y)).unique (dworkTeichLift_unique p j (x*y)).exists.choose_spec
    exact ⟨by rw [mul_pow,dworkTeichLift_pow,dworkTeichLift_pow],
      by rw [map_mul,dworkTeichLift_reduction,dworkTeichLift_reduction,map_mul]⟩

/-- The chosen lifts are available over every finite field of characteristic p. -/
def dworkResidueEmbedding (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    F →+* dworkResidue p := by
  let : Algebra (ZMod p) F := ZMod.algebra _ _
  let : Algebra (ZMod p) (dworkResidue p) := ZMod.algebra _ _
  exact (IsAlgClosed.lift (R:=ZMod p) (S:=F) (M:=dworkResidue p)).toRingHom

end DimensionGrowth.BettiPhaseGraph
