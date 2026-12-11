/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveCharacterDescent
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! An irreducible representation in characteristic two with finite
commutative image has odd monodromy, including over nonsplitting fields. -/
public section
open Module
namespace DimensionGrowth.Fourier

theorem odd_kernelIndex_of_commutative_irreducible {S Γ W : Type*} [Field S] [Finite S] [CharP S 2]
    [Group Γ] [AddCommGroup W] [Module S W] [FiniteDimensional S W]
    (ρ : Representation S Γ W) (simple : ρ.IsIrreducible) (comm : ∀ g h, Commute (ρ g) (ρ h)) :
    Odd ρ.ker.index := by
  classical
  have : Finite W := Module.finite_of_finite S
  have : Finite (Module.End S W) := Finite.of_injective (fun f : Module.End S W ↦ (f : W → W)) DFunLike.coe_injective
  let G := ρ.asGroupHom.range
  have ker : ρ.ker = ρ.asGroupHom.ker := by
    ext g
    exact ⟨fun h ↦ Units.ext h,fun h ↦ congrArg Units.val h⟩
  rw [ker, Subgroup.index_ker]
  by_contra notOdd
  have dvd : 2 ∣ Nat.card G := (Nat.not_odd_iff_even.mp notOdd).two_dvd
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 dvd
  obtain ⟨g,hg⟩ := x.property
  have square : ρ g * ρ g = 1 := by
    have sq : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
    rw [pow_two] at sq
    have eq := congrArg (fun a : G ↦ (a.val : Module.End S W)) sq
    change (x.val : Module.End S W) * (x.val : Module.End S W) = 1 at eq
    rw [←hg] at eq
    exact eq
  have eqv (h : Γ) (v : W) : ((ρ g - 1) : Module.End S W) ((ρ h) v) =
      ρ h (((ρ g - 1) : Module.End S W) v) := by
    simp only [LinearMap.sub_apply,one_apply_eq_self,map_sub]
    exact congrArg (· - ρ h v) (DFunLike.congr_fun (comm g h).eq v)
  let e := ((ρ g - 1) : Module.End S W).intertwiningMap_of_isIntertwiningMap ρ ρ eqv
  have squareZero (v : W) : e (e v) = 0 := by
    have eq := DFunLike.congr_fun square v
    change ρ g (ρ g v) = v at eq
    change ρ g (ρ g v - v) - (ρ g v - v) = 0
    rw [map_sub,eq]
    have two (y : W) : y+y=0 := by
      rw [←two_smul S,show (2:S)=0 by exact_mod_cast CharP.cast_eq_zero S 2,zero_smul]
    calc
      _ = (v+v) - (ρ g v + ρ g v) := by abel
      _ = 0 := by rw [two,two,sub_self]
  have ez : ∀ v, e v = 0 := by
    rcases Representation.IsIrreducible.injective_or_eq_zero e with inj | zero
    · exact fun v ↦ inj ((squareZero v).trans (map_zero e).symm)
    · exact fun v ↦ DFunLike.congr_fun zero v
  have trivial : ρ.asGroupHom g = 1 := by
    apply Units.ext
    apply LinearMap.ext
    exact fun v ↦ sub_eq_zero.mp (ez v)
  have one : x = 1 := Subtype.ext (hg.symm.trans trivial)
  rw [one,orderOf_one] at hx
  omega

end DimensionGrowth.Fourier
