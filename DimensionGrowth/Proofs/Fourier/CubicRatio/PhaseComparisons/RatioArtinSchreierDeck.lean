/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCharacterSwan
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierTraceDescent
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioGeometricFundamentalGroup
import Mathlib.FieldTheory.Normal.Basic

/-! Detection of a changed Artin–Schreier character on actual Galois
elements under a lift of the ratio-curve deck involution. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth
open ArtinSchreierInfinity TauCeti.ArtinSchreier
variable {E Ω C : Type*} [Field E] [Field Ω] [Algebra E Ω] [Normal E Ω] [Field C]
  {p : ℕ} [Fact p.Prime] [CharP E p]

/-- Every prescribed prime-field translation of a root of an irreducible
Artin–Schreier polynomial is induced by a genuine ambient Galois element. -/
theorem ratioAS_existsGaloisTranslation {a : E} {w : Ω} (root : w^p-w=algebraMap E Ω a)
    (irr : Irreducible (X^p-X-Polynomial.C a : E[X])) (c : ZMod p) :
    ∃ g : Gal(Ω/E),g w=w+(ZMod.cast c : Ω) := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap E Ω).injective p
  let P : E[X] := X^p-X-Polynomial.C a
  have monic : P.Monic := by
    have lo : (X+Polynomial.C a).degree < ↑p := by
      rw [degree_X_add_C]
      exact_mod_cast (Fact.out : p.Prime).one_lt
    convert monic_X_pow_sub lo using 1
    dsimp only [P]
    ring
  have zero : aeval w P=0 := by simp [P,root]
  have mp := minpoly.eq_of_irreducible_of_monic irr zero monic
  have fixed : (ZMod.cast c : Ω)^p=(ZMod.cast c : Ω) := by
    change (ZMod.castHom (m:=p) dvd_rfl Ω c)^p=_
    rw [←map_pow,ZMod.pow_card]
    rfl
  apply minpoly.exists_algEquiv_of_root' (show IsAlgebraic E w from ⟨P,irr.ne_zero,zero⟩)
  rw [←mp]
  simp only [map_sub,map_pow,aeval_X,aeval_C,add_pow_char,fixed]
  linear_combination root

/-- If the forward deck difference is a nonzero Artin–Schreier class,
the inverse-translation convention for the given prime-field character
takes different values at a pair related by the actual geometric conjugacy.
The lift of the involution need not square to the identity. -/
theorem ratioAS_primeCharacter_moved (τ : E ≃+* E) (δ : Ω ≃+* Ω)
    (over : ∀ a : E,δ (algebraMap E Ω a)=algebraMap E Ω (τ a))
    {a : E} {z : Ω} (root : z^p-z=algebraMap E Ω a)
    (irr : Irreducible (X^p-X-Polynomial.C (τ a-a) : E[X])) (ψ : AddChar (ZMod p) C) (non : ψ≠1) :
    ∃ g h : Gal(Ω/E),(∀ x : Ω,h (δ x)=δ (g x)) ∧ primeCharacter ψ root h≠primeCharacter ψ root g := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap E Ω).injective p
  have eq : (δ z-z)^p-(δ z-z)=algebraMap E Ω (τ a-a) := by
    rw [sub_pow_char,map_sub,←over,←root,map_sub,map_pow]
    ring
  obtain ⟨c,nc⟩ := AddChar.ne_one_iff.mp non
  obtain ⟨h,move⟩ := ratioAS_existsGaloisTranslation eq irr c
  let g : Gal(Ω/E) := AlgEquiv.ofCommutes (δ.trans (h.toRingEquiv.trans δ.symm)) fun a ↦ by
    change δ.symm (h (δ (algebraMap E Ω a)))=_
    rw [over,h.commutes,←over,δ.symm_apply_apply]
  have conjugate (x : Ω) : h (δ x)=δ (g x) := (δ.apply_symm_apply _).symm
  refine ⟨g,h,conjugate,?_⟩
  let tg := (translationHom root g).toAdd
  let th := (translationHom root h).toAdd
  have fix (v : ZMod p) : δ (ZMod.cast v : Ω)=(ZMod.cast v : Ω) := by
    rw [ZMod.cast_eq_val,map_natCast]
  have gh : h z=z+(ZMod.cast th : Ω) := aut_apply_eq_add_translationHom root h
  have gg : g z=z+(ZMod.cast tg : Ω) := aut_apply_eq_add_translationHom root g
  have add : tg=th+c := by
    apply (ZMod.castHom (m:=p) dvd_rfl Ω).injective
    rw [map_add]
    change (ZMod.cast tg : Ω)=(ZMod.cast th : Ω)+(ZMod.cast c : Ω)
    rw [map_sub,conjugate,gg,map_add,fix,gh] at move
    linear_combination move
  intro same
  have vals : ψ th=ψ tg := congrArg Units.val (inv_injective (show
    (ψ.toMonoidHom.toHomUnits (.ofAdd th))⁻¹=(ψ.toMonoidHom.toHomUnits (.ofAdd tg))⁻¹ from same))
  rw [add,AddChar.map_add_eq_mul] at vals
  exact nc (mul_left_cancel₀ (ψ.toMonoidHom.toHomUnits (.ofAdd th)).ne_zero (vals.symm.trans (mul_one _).symm))

variable {k : Type*} [Field k] [Fintype k] [CharP k p] [Algebra (ZMod p) k]
  [Algebra k E] [Algebra k Ω] [IsScalarTower k E Ω]

/-- The same test on the original q-element torsor. The parameter h is the
trace-pairing representative of this particular coefficient character. -/
theorem ratioAS_finiteCharacter_moved (τ : E ≃+* E) (δ : Ω ≃+* Ω)
    (over : ∀ a : E,δ (algebraMap E Ω a)=algebraMap E Ω (τ a))
    {a : E} {z : Ω} (root : z^Fintype.card k-z=algebraMap E Ω a)
    (ψ : AddChar k C) (θ : AddChar (ZMod p) C) (nt : θ≠1) (h : k)
    (phase : ∀ t,ψ t=θ (Algebra.trace (ZMod p) k (h*t)))
    (irr : Irreducible (X^p-X-Polynomial.C (τ (algebraMap k E h*a)-algebraMap k E h*a) : E[X])) :
    ∃ g g' : Gal(Ω/E),(∀ x : Ω,g' (δ x)=δ (g x)) ∧
      ArtinSchreierTwist.character ψ root g'≠ArtinSchreierTwist.character ψ root g := by
  rw [character_traceRoot_of_factor ψ θ h phase root]
  exact ratioAS_primeCharacter_moved τ δ over (traceRoot_equation h root) irr θ nt

/-- Trace descent for an arbitrary nontrivial character of the original
finite field, for a deck action fixing the finite constant field. -/
theorem ratioAS_nontrivialCharacter_moved (τ : E ≃+* E) (δ : Ω ≃+* Ω)
    (over : ∀ a : E,δ (algebraMap E Ω a)=algebraMap E Ω (τ a))
    (fixed : ∀ t : k,τ (algebraMap k E t)=algebraMap k E t)
    {a : E} {z : Ω} (root : z^Fintype.card k-z=algebraMap E Ω a)
    (ψ : AddChar k C) (nt : ψ≠1)
    (irr : ∀ h : k,h≠0 → Irreducible (X^p-X-Polynomial.C (algebraMap k E h*(τ a-a)) : E[X])) :
    ∃ g g' : Gal(Ω/E),(∀ x : Ω,g' (δ x)=δ (g x)) ∧
      ArtinSchreierTwist.character ψ root g'≠ArtinSchreierTwist.character ψ root g := by
  obtain ⟨θ,h,nθ,nh,factor⟩ := finiteField_trace_factor (p:=p) ψ nt
  apply ratioAS_finiteCharacter_moved τ δ over root ψ θ nθ h factor
  rw [map_mul,fixed,←mul_sub]
  exact irr h nh

end DimensionGrowth
