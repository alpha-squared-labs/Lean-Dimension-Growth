/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.FiniteGaussSumLifting
public import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Algebra.Field.GeomSum

/-! Counting power-map fibres by multiplicative characters, compatibly with
the field norm. This is the multiplicative Fourier expansion of the Fermat
phase over every finite extension of a splitting field. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] (E : Type) [Field E] [Fintype E] [Algebra k E]

private theorem fieldSum_units {F : Type} [Field F] [Fintype F] (f : F → ℂ) :
    (∑ x : F, f x) = f 0 + ∑ u : Fˣ, f u := by
  classical
  have units : (∑ u : Fˣ, f u) = ∑ x : F with x ≠ 0, f x := by
    calc
      _ = ∑ y : {x : F // x ≠ 0}, f y.val := unitsEquivNeZero.sum_comp _
      _ = _ := (Finset.sum_subtype _ (p := fun x : F ↦ x ≠ 0) (fun x ↦ by simp) f).symm
  rw [units,Finset.filter_ne',add_comm,Finset.sum_erase_add _ _ (Finset.mem_univ 0)]

/-- The number of d-th roots of a unit is the geometric sum of the
norm-lift of a base-field character of exact order d. -/
theorem powerFiber_eq_characterSum {d : ℕ} (χ : MulChar k ℂ) (ord : orderOf χ = d) (x : Eˣ) :
    (Nat.card {u : Eˣ // u^d = x} : ℂ) =
      ∑ j : Fin d, (χ (Algebra.norm k (x:E)))^j.val := by
  classical
  let N := Units.map (Algebra.norm k (S := E))
  obtain ⟨g,gen⟩ := IsCyclic.exists_monoid_generator (α := Eˣ)
  have genN (y : kˣ) : y ∈ Subgroup.zpowers (N g) := by
    obtain ⟨u, rfl⟩ := FiniteField.unitsMap_norm_surjective k E y
    obtain ⟨n,rfl⟩ := gen u
    exact mem_powers_iff_mem_zpowers.mp ⟨n, (map_pow N g n).symm⟩
  have period (n : ℕ) : d ∣ n ↔ (χ ((N g : kˣ) : k))^n = 1 := by
    rw [←ord,orderOf_dvd_iff_pow_eq_one,MulChar.eq_iff genN, MulChar.pow_apply_coe,MulChar.one_apply_coe]
  have value (u : Eˣ) : χ ((N u : kˣ):k)^d = 1 := by
    rw [←MulChar.pow_apply_coe,←ord,pow_orderOf_eq_one,MulChar.one_apply_coe]
  change _ = ∑ j : Fin d, (χ ((N x : kˣ):k))^j.val
  rw [Fin.sum_univ_eq_sum_range]
  by_cases hx : χ ((N x : kˣ):k) = 1
  · obtain ⟨t,ht⟩ := gen x
    change g^t = x at ht
    have ht' : d ∣ t := (period t).mpr (by simpa only [←ht,map_pow,Units.val_pow_eq_pow_val] using hx)
    obtain ⟨v,hv⟩ := ht'
    let u := g^v
    have hu : u^d = x := by rw [←ht,hv,Nat.mul_comm,pow_mul]
    have hcard : d ∣ Nat.card Eˣ := (period _).mpr (by
      rw [← map_pow, ←Units.val_pow_eq_pow_val, ←map_pow N, pow_card_eq_one',map_one,Units.val_one,map_one])
    let f : Eˣ →* Eˣ := powMonoidHom d
    have card : Nat.card {u : Eˣ // u^d = x} = d := by
      rw [←hu]
      exact (Nat.card_congr (f.fiberEquivKer u)).trans
        ((IsCyclic.card_powMonoidHom_ker (G := Eˣ) d).trans (Nat.gcd_eq_right hcard))
    rw [card,hx]
    simp
  · have empty : IsEmpty {u : Eˣ // u^d = x} := ⟨fun ⟨u,hu⟩ ↦ hx (by
      rw [←hu,map_pow,Units.val_pow_eq_pow_val,map_pow,value])⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, geom_sum_eq hx,value,sub_self,zero_div]

/-- The complete monomial sum on an extension as a sum of lifted Gauss sums. -/
theorem monomialPhase_gaussSpectrum {d : ℕ} (χ : MulChar k ℂ) (ord : orderOf χ = d+1)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    (∑ x : E, ψ (Algebra.trace k E (x^(d+1)))) =
      -∑ j : Fin d, (-gaussSum (χ^(j.val+1)) ψ)^(Module.finrank k E) := by
  classical
  let θ := extendChar (E := E) ψ
  have nontriv : θ ≠ 1 := by
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
    obtain ⟨b,hb⟩ := Algebra.trace_surjective k E a
    exact AddChar.ne_one_iff.mpr ⟨b,by simpa only [θ,extendChar,AddChar.coe_mk,hb] using ha⟩
  have expansion : (∑ u : Eˣ, θ ((u:E)^(d+1))) =
      ∑ j : Fin (d+1), ∑ u : Eˣ, (χ (Algebra.norm k (u:E)))^j.val * θ u := by
    change (∑ u : Eˣ, (fun x : Eˣ ↦ θ (x:E)) (u^(d+1))) = _
    rw [← Fintype.sum_fiberwise' (fun u : Eˣ ↦ u^(d+1)) (fun x : Eˣ ↦ θ (x:E)),Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
      powerFiber_eq_characterSum E χ ord, Finset.sum_mul]
  have terms (j : Fin d) : (∑ u : Eˣ, χ (Algebra.norm k (u:E))^(j.val+1) * θ u) =
      -(-gaussSum (χ^(j.val+1)) ψ)^(Module.finrank k E) := by
    have hχ : χ^(j.val+1) ≠ 1 := fun h ↦ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : j.val+1 < d+1))
      (ord ▸ orderOf_dvd_of_pow_eq_one h)
    have H := gaussSum_normTrace_lift E ψ _ hχ
    rw [fieldSum_units] at H
    simpa only [θ,extendChar,AddChar.coe_mk,Algebra.norm_zero,MulChar.map_zero,zero_pow (Nat.succ_ne_zero _),zero_mul,zero_add,MulChar.pow_apply' (χ := χ) (Nat.succ_ne_zero _)] using H
  change (∑ x : E, θ (x^(d+1))) = _
  rw [fieldSum_units]
  simp only [zero_pow (Nat.succ_ne_zero _),expansion,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,
    Fin.val_succ,terms,Finset.sum_neg_distrib]
  have base : θ 0 + ∑ u : Eˣ, θ u = 0 := (fieldSum_units (fun x : E ↦ θ x)).symm.trans (AddChar.sum_eq_zero_of_ne_one nontriv)
  linear_combination base

end DimensionGrowth
