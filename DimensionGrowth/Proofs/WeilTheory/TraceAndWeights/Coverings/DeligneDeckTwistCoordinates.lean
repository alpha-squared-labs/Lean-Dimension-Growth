/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePhaseDeckFixed

/-! Arithmetic equations for the twists by every additive translation and
quadratic sign over a specified finite extension. In particular no division
by the extension degree is needed when it is divisible by the characteristic. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) (g : k × Bool)
local notation "φ" => phaseFieldFrobenius j
local notation "Fr" => FiniteField.frobeniusAlgHom k (Alg k)
local notation "sign" => (if g.2 then (-1 : Alg k) else 1)

structure DeckTwistCoordinates where
  additive : Alg k
  square : Alg k
  offset : E
  scale : E
  nonzero : square ≠ 0
  additiveMove : (φ) additive = additive + algebraMap k (Alg k) g.1
  squareMove : (φ) square = (sign) * square
  offset_eq : j offset = additive^Fintype.card k - additive
  scale_eq : j scale = square^2

def deckTwistCoordinates : DeckTwistCoordinates j g := by
  apply Classical.choice
  let : Algebra E (Alg k) := j.toRingHom.toAlgebra
  obtain ⟨a,ha⟩ := exists_root E (Alg k) (algebraMap k (Alg k) g.1)
  have ha' : (φ) a = a + algebraMap k (Alg k) g.1 := by rw [phaseFieldFrobenius_apply]; linear_combination ha
  have q := Fintype.one_lt_card (α := E)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (sign) (by omega : 0 < Fintype.card E - 1)
  have sn : (sign) ≠ 0 := by split <;> simp
  have un : u ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega)] at hu
    exact sn hu.symm
  have hu' : (φ) u = (sign)*u := by
    rw [phaseFieldFrobenius_apply,show Fintype.card E = Fintype.card E-1+1 by omega,pow_succ,hu]
  have fixedA : (φ) (a^Fintype.card k - a) = a^Fintype.card k - a := by
    rw [map_sub,map_pow,ha']
    change (Fr) (a+algebraMap k (Alg k) g.1) - _ = (Fr) a - a
    rw [map_add,AlgHom.commutes]
    abel
  have fixedU : (φ) (u^2) = u^2 := by rw [map_pow,hu',mul_pow]; split <;> simp
  obtain ⟨a₀,eqA⟩ := (phaseFieldFrobenius_fixed_iff j _).mp fixedA
  obtain ⟨u₀,eqU⟩ := (phaseFieldFrobenius_fixed_iff j _).mp fixedU
  exact ⟨⟨a,u,a₀,u₀,un,ha',hu',eqA,eqU⟩⟩

namespace DeckTwistCoordinates
variable (D : DeckTwistCoordinates j g) (r s : E)

/-- The shifted additive cover over E represents precisely the geometric
roots with the specified Frobenius translation. -/
def additiveEquiv : {v : E // v^Fintype.card k-v = r-D.offset} ≃
    {v : Fibre k (j r) // (φ) v.val = v.val + algebraMap k (Alg k) g.1} := by
  let lift (v : E) := j v + D.additive
  have asEq (v : E) : (lift v)^Fintype.card k-lift v = j (v^Fintype.card k-v) + j D.offset := by
    change (Fr) (j v + D.additive) - _ = _
    rw [map_add,map_sub,map_pow,D.offset_eq]
    change (j v)^Fintype.card k+D.additive^Fintype.card k - (j v+D.additive) = _
    ring
  let f (v : {v : E // v^Fintype.card k-v = r-D.offset}) :
      {v : Fibre k (j r) // (φ) v.val = v.val + algebraMap k (Alg k) g.1} :=
    ⟨⟨lift v.val,by rw [asEq,v.property,map_sub]; abel⟩, by
      change (φ) (j v.val + D.additive) = _
      rw [map_add,(phaseFieldFrobenius_fixed_iff j _).mpr ⟨v.val,rfl⟩,D.additiveMove]
      dsimp only [lift]
      abel⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    exact Subtype.ext (j.injective (add_right_cancel (congrArg (fun u ↦ u.val.val) h)))
  · intro v
    have fixed : (φ) (v.val.val - D.additive) = v.val.val-D.additive := by rw [map_sub,v.property,D.additiveMove]; abel
    obtain ⟨x,hx⟩ := (phaseFieldFrobenius_fixed_iff j _).mp fixed
    have lifts : lift x = v.val.val := by dsimp [lift]; rw [hx]; abel
    have eq := asEq x
    rw [lifts,v.val.property] at eq
    have mem : x^Fintype.card k-x = r-D.offset := j.injective (by
      change j (x^Fintype.card k-x) = j (r-D.offset)
      rw [map_sub j r D.offset]
      exact eq_sub_of_add_eq eq.symm)
    exact ⟨⟨x,mem⟩,Subtype.ext (Subtype.ext lifts)⟩

/-- The square-root coordinate has the prescribed Frobenius sign precisely
when it is the chosen geometric generator times an element of E. -/
def squareEquiv : {v : E // D.scale*v^2 = s} ≃
    {v : {x : Alg k // x^2 = j s} // (φ) v.val = if g.2 then -v.val else v.val} := by
  have sn : (sign) ≠ 0 := by split <;> simp
  have signEq (v : Alg k) : (sign)*v = if g.2 then -v else v := by split <;> simp
  let f (v : {v : E // D.scale*v^2 = s}) :
      {v : {x : Alg k // x^2 = j s} // (φ) v.val = if g.2 then -v.val else v.val} :=
    ⟨⟨D.square*j v.val,by rw [mul_pow,← D.scale_eq,← map_pow,← map_mul,v.property]⟩, by
      change (φ) (D.square*j v.val) = _
      rw [map_mul,D.squareMove,(phaseFieldFrobenius_fixed_iff j _).mpr ⟨v.val,rfl⟩,mul_assoc]
      exact signEq _⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    exact Subtype.ext (j.injective (mul_left_cancel₀ D.nonzero (congrArg (fun u ↦ u.val.val) h)))
  · intro v
    have fixed : (φ) (v.val.val/D.square) = v.val.val/D.square := by
      rw [map_div₀,v.property,← signEq,D.squareMove,mul_div_mul_left _ _ sn]
    obtain ⟨x,hx⟩ := (phaseFieldFrobenius_fixed_iff j _).mp fixed
    have lifts : D.square*j x = v.val.val := by rw [hx,mul_comm,div_mul_cancel₀ _ D.nonzero]
    have mem : D.scale*x^2 = s := j.injective (by
      change j (D.scale*x^2) = j s
      rw [map_mul,map_pow,D.scale_eq,← mul_pow,lifts,v.val.property])
    exact ⟨⟨x,mem⟩,Subtype.ext (Subtype.ext lifts)⟩

end DeckTwistCoordinates
end DimensionGrowth.Deligne
