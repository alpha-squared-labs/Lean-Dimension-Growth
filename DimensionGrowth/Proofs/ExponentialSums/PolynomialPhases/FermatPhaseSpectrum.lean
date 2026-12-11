/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatLineSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! The Fermat fibre in Deligne, Weil I, (8.10)–(8.11). Its finite-field
power traces determine the rank and weight of any invertible middle
Frobenius operator satisfying the signed trace formula. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] (ψ : AddChar k ℂ) {d : ℕ} (m : ℕ)

abbrev FermatIndices (d m : ℕ) := Fin m → FermatLineRoots ψ d
def fermatEigenvalue (i : FermatIndices ψ d m) : ℂ := ∏ j, ((i j):ℂ)

/-- The tensor spectrum gives every power trace, including its sign. -/
theorem fermatPhase_trace (nt : ψ ≠ 1) (tame : ((d+1 : ℕ):k) ≠ 0)
    (E : Type) [Field E] [Fintype E] [Algebra k E] :
    (∑ x : Vec E m, ψ (Algebra.trace k E (∑ j, (x j)^(d+1)))) =
      (-1:ℂ)^m * ∑ i : FermatIndices ψ d m, (fermatEigenvalue ψ m i)^Module.finrank k E := by
  let θ := extendChar (E := E) ψ
  have charSum (f : Fin m → E) (s : Finset (Fin m)) : θ (∑ j ∈ s,f j) = ∏ j ∈ s, θ (f j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [hj,θ.map_add_eq_mul,ih]
  have line := fermatLine_trace ψ nt tame E
  change (∑ x : E, θ (x^(d+1))) = _ at line
  change (∑ x : Fin m → E, θ (∑ j, (x j)^(d+1))) = _
  simp_rw [charSum]
  rw [←Fintype.prod_sum (fun (_ : Fin m) (t : E) ↦ θ (t^(d+1)))]
  simp only [line,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [neg_pow]
  congr 1
  simp only [fermatEigenvalue,←Finset.prod_pow]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Fintype.prod_sum (fun (_ : Fin m) (z : FermatLineRoots ψ d) ↦ (z:ℂ)^Module.finrank k E)

/-- There are (degree−1)^m entries, and each has absolute value q^(m/2). -/
theorem fermatPhase_pureSpectrum (nt : ψ ≠ 1) (tame : ((d+1 : ℕ):k) ≠ 0) :
    Fintype.card (FermatIndices ψ d m) = d^m ∧
    ∀ i : FermatIndices ψ d m, ‖fermatEigenvalue ψ m i‖ = (Real.sqrt (Fintype.card k))^m := by
  obtain ⟨card,pure⟩ := fermatLine_pureSpectrum ψ nt tame
  constructor
  · simp [FermatIndices,card]
  · intro i
    simp [fermatEigenvalue,norm_prod,pure]

/-- Once a middle-degree trace formula is available on the Fermat fibre,
its operator has the predicted rank and all its complex eigenvalues have
the predicted weight. The hypothesis is the geometric signed trace formula
over finite extensions, with no rank or eigenvalue conditions. -/
theorem fermatMiddle_rank_weight (nt : ψ ≠ 1) (tame : ((d+1 : ℕ):k) ≠ 0)
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ι : K →+* ℂ) (F : V ≃ₗ[K] V)
    (trace : ∀ (E : Type) [Field E] [Fintype E] [Algebra k E],
      ι (LinearMap.trace K V (F.toLinearMap ^ Module.finrank k E)) =
        (-1:ℂ)^m * ∑ x : Vec E m, ψ (Algebra.trace k E (∑ j, (x j)^(d+1)))) :
    Module.finrank K V = d^m ∧
    ∀ z : (F.toLinearMap.charpoly.map ι).roots, ‖(z:ℂ)‖ = (Real.sqrt (Fintype.card k))^m := by
  classical
  let P := F.toLinearMap.charpoly.map ι
  let a (z : P.roots) := (z:ℂ)
  let b := @fermatEigenvalue k _ _ ψ d m
  have an (z : P.roots) : a z ≠ 0 := by
    intro h
    have ev : P.IsRoot (a z) := Polynomial.isRoot_of_mem_roots Multiset.coe_mem
    rw [h,Polynomial.zero_isRoot_iff_coeff_zero_eq_zero] at ev
    change (F.toLinearMap.charpoly.map ι).coeff 0 = 0 at ev
    rw [Polynomial.coeff_map,map_eq_zero] at ev
    obtain ⟨v,nv,hv⟩ := (LinearMap.charpoly_constantCoeff_eq_zero_iff _).mp ev
    exact nv (F.injective (hv.trans (map_zero F).symm))
  obtain ⟨size,purity⟩ := fermatPhase_pureSpectrum ψ m nt tame
  have bn (i) : b i ≠ 0 := norm_ne_zero_iff.mp ((purity i).trans_gt
    (pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) m)).ne'
  have moments (n : ℕ) : ∑ z, a z^(n+1) = ∑ i, b i^(n+1) := by
    let p := ringChar k
    let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    let E := FiniteField.Extension k p (n+1)
    let : Fintype E := Fintype.ofFinite _
    have eq := trace E
    rw [fermatPhase_trace ψ m nt tame E,←mul_assoc,←mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,
      show Module.finrank k E = n+1 from FiniteField.finrank_extension k p (n+1)] at eq
    rw [←eq,Stacks.EtaleCohomology.map_trace_pow_eq_sum_roots_map_pow,Finset.sum_eq_multiset_sum]
    exact congrArg Multiset.sum (Multiset.map_univ _ (fun z : ℂ ↦ z^(n+1)))
  have rank : Fintype.card P.roots = Module.finrank K V := by
    rw [Multiset.card_coe,←(IsAlgClosed.splits P).natDegree_eq_card_roots]
    exact (Polynomial.natDegree_map _).trans F.toLinearMap.charpoly_natDegree
  refine ⟨rank.symm.trans ((powerTraces_card an bn moments).trans size),fun z ↦ ?_⟩
  have count := powerTraces_fiber_card (a := a) (b := b) moments (an z)
  have pos : 0 < (Finset.univ.filter (fun t ↦ a t = a z)).card := Finset.card_pos.mpr ⟨z,by simp⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (count ▸ pos)
  exact (congrArg norm (Finset.mem_filter.mp hi).2).symm.trans (purity i)

end DimensionGrowth
