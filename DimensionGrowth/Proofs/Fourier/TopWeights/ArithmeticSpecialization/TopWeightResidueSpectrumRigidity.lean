/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidueExtensions
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalPowerSums
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalitySignedProgressionTrace

/-! Rigidity of the top-weight multiset from the actual extension sums
once the higher cohomological degrees vanish. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
open Deligne EllipticArtinSchreier
set_option autoImplicit false

private def signedCount (d : ℕ) (s : ℕ → Multiset ℂ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (2*d+1), (-1:ℂ)^j * (s j).count x

private theorem power_sum_over_support (d m : ℕ) (s : ℕ → Multiset ℂ) (S : Finset ℂ)
    (sub : ∀ j ∈ Finset.range (2*d+1), (s j).toFinset ⊆ S) :
    alternatingRootPowers d m s = ∑ x ∈ S, signedCount d s x * x^m := by
  have expand (j : ℕ) (hj : j ∈ Finset.range (2*d+1)) :
      ((s j).map (·^m)).sum = ∑ x ∈ S, ((s j).count x : ℂ) * x^m := by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    apply Finset.sum_subset (sub j hj)
    intro x _ absent
    rw [Multiset.count_eq_zero.mpr (fun h ↦ absent (Multiset.mem_toFinset.mpr h)),Nat.cast_zero,zero_mul]
  simp only [signedCount,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [expand j hj,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc ..).symm

private theorem signedCount_eq_of_powerError (d : ℕ) (s t : ℕ → Multiset ℂ)
    {C R : ℝ} (hr : 0 < R) (hc : 0 ≤ C) (N : ℕ)
    (error : ∀ m ≥ N, ‖alternatingRootPowers d m s - alternatingRootPowers d m t‖ ≤ C*R^m)
    (x : ℂ) (large : R < ‖x‖) : signedCount d s x = signedCount d t x := by
  classical
  let I := Finset.range (2*d+1)
  let S := insert x (I.biUnion fun j ↦ (s j).toFinset ∪ (t j).toFinset)
  let coeff (z : ℂ) := signedCount d s z - signedCount d t z
  have both (j : ℕ) (hj : j ∈ I) (z : ℂ) (hz : z ∈ (s j).toFinset ∪ (t j).toFinset) : z ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j,hj,hz⟩)
  have cancel (m : ℕ) : ∑ z : S, coeff z.val * z.val^m = alternatingRootPowers d m s - alternatingRootPowers d m t := by
    rw [Finset.sum_coe_sort S (fun z ↦ coeff z * z^m)]
    simp only [coeff,sub_mul,Finset.sum_sub_distrib]
    rw [←power_sum_over_support d m s S (fun j hj z hz ↦ both j hj z (Finset.mem_union_left _ hz)),
      ←power_sum_over_support d m t S (fun j hj z hz ↦ both j hj z (Finset.mem_union_right _ hz))]
  have van := EndpointOrthogonality.highPowerCoefficient_cancel (fun z : S ↦ z.val) (fun z ↦ coeff z.val)
    hr hc N (fun m hm ↦ (cancel m) ▸ error m hm) x large
  let x' : S := ⟨x,Finset.mem_insert_self ..⟩
  have one : Finset.univ.filter (fun z : S ↦ z.val = x) = {x'} := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
  rw [one,Finset.sum_singleton] at van
  exact sub_eq_zero.mp van

private theorem signedCount_eq_of_powers (d : ℕ) (s t : ℕ → Multiset ℂ)
    (power : ∀ m, 0 < m → alternatingRootPowers d m s = alternatingRootPowers d m t)
    {x : ℂ} (nonzero : x ≠ 0) : signedCount d s x = signedCount d t x := by
  have pos := norm_pos_iff.mpr nonzero
  exact signedCount_eq_of_powerError d s t (half_pos pos) (C := 0) le_rfl 1
    (fun m hm ↦ by rw [power m hm,sub_self,norm_zero,zero_mul]) x (half_lt_self pos)

/-- A point-count main term of multiplicity one detects a simple root of
the top compact polynomial if the lower degrees exclude that root. -/
theorem alternatingRootPowers_topMultiplicity_of_powerError (d : ℕ) (s : ℕ → Multiset ℂ)
    (T : ℂ) (lower : ∀ j < 2*d, T ∉ s j) {C R : ℝ} (hr : 0 < R) (hc : 0 ≤ C)
    (large : R < ‖T‖) (N : ℕ)
    (error : ∀ m ≥ N, ‖alternatingRootPowers d m s - T^m‖ ≤ C*R^m) :
    (s (2*d)).count T = 1 := by
  let t (j : ℕ) : Multiset ℂ := if j = 0 then {T} else 0
  have refPower (m : ℕ) : alternatingRootPowers d m t = T^m := by
    simp [alternatingRootPowers,t,Finset.sum_ite_eq',apply_ite]
  have eq := signedCount_eq_of_powerError d s t hr hc N
    (fun m hm ↦ (refPower m) ▸ error m hm) T large
  have top : signedCount d s T = (-1:ℂ)^(2*d) * (s (2*d)).count T := by
    apply Finset.sum_eq_single_of_mem (2*d) (Finset.mem_range.mpr (by omega))
    intro j hj ne
    rw [Multiset.count_eq_zero.mpr (lower j (by have := Finset.mem_range.mp hj; omega)),Nat.cast_zero,mul_zero]
  have ref : signedCount d t T = 1 := by
    simp [signedCount,t,Finset.sum_ite_eq',apply_ite]
  rw [top,ref] at eq
  simpa using eq

/-- Equal alternating power traces and the cohomological weight bound
identify the whole highest-weight multiset in the last surviving degree.
The comparison works over any finite field of definition of the spectra. -/
theorem alternatingRootPowers_topRoots_unique {n i : ℕ} {Q : ℝ} (q : 1 < Q)
    (M L : ℕ → Multiset ℂ) (hi : i ≤ 2*n) (cutM : ∀ j > i, M j = 0) (cutL : ∀ j > i, L j = 0)
    (weightsM : ∀ j, ∀ β ∈ M j, ∃ w : ℤ, w ≤ j ∧ ‖β‖ = Q^((w:ℝ)/2))
    (weightsL : ∀ j, ∀ β ∈ L j, ∃ w : ℤ, w ≤ j ∧ ‖β‖ = Q^((w:ℝ)/2))
    (powers : ∀ m, 0 < m → alternatingRootPowers n m M = alternatingRootPowers n m L) :
    let P := fun α : ℂ ↦ ‖α‖ = Q^((i:ℝ)/2)
    (M i).filter P = (L i).filter P := by
  intro P
  ext x
  by_cases hit : P x
  · have wt : ‖x‖ = Q^((i:ℝ)/2) := hit
    have nz : x ≠ 0 := norm_pos_iff.mp (wt ▸ Real.rpow_pos_of_pos (zero_lt_one.trans q) _)
    have atTop {s : ℕ → Multiset ℂ} (cut : ∀ j > i, s j = 0)
        (weights : ∀ j, ∀ β ∈ s j, ∃ w : ℤ, w ≤ j ∧ ‖β‖ = Q^((w:ℝ)/2)) :
        signedCount n s x = (-1:ℂ)^i * (s i).count x := by
      apply Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))
      intro j _ ne
      have no : x ∉ s j := by
        intro belongs
        by_cases gt : i < j
        · rw [cut j gt] at belongs
          exact Multiset.notMem_zero _ belongs
        obtain ⟨w,le,eq⟩ := weights j x belongs
        have ex := (Real.strictMono_rpow_of_base_gt_one q).injective (eq.symm.trans wt)
        have ew : (w:ℝ) = i := by linarith
        have : w = (i:ℤ) := by exact_mod_cast ew
        omega
      simp [Multiset.count_eq_zero.mpr no]
    have eq := signedCount_eq_of_powers n M L powers nz
    rw [atTop cutM weightsM,atTop cutL weightsL] at eq
    have cnt : (M i).count x = (L i).count x := by
      exact_mod_cast mul_left_cancel₀ (pow_ne_zero i (by norm_num : (-1:ℂ) ≠ 0)) eq
    simpa [Multiset.count_filter,hit] using cnt
  · simp [hit]

/-- Two compatible choices of a compact residue spectrum have exactly the
same weight-i roots in the last surviving degree, including multiplicity. -/
theorem compactFibreSpectrum_topRoots_unique {k : Type} [Field k] [Fintype k] {p n : ℕ}
    {A : Phase k p n} {ψ : AddChar k ℂ} {z : Vec (Alg k) p}
    {seed seed' : EtaleData} {ι ι' : Coeff →+* ℂ}
    (M : CompactFibreSpectrum seed ι A ψ z) (L : CompactFibreSpectrum seed' ι' A ψ z)
    {i : ℕ} (hi : i ≤ 2*n) (cutM : ∀ j > i, M.roots j = 0) (cutL : ∀ j > i, L.roots j = 0) :
    let P := fun α : ℂ ↦ ‖α‖ = residueSize (parameterResidueField z)^((i:ℝ)/2)
    (M.roots i).filter P = (L.roots i).filter P := by
  let Q := residueSize (parameterResidueField z)
  have q : 1 < Q := by
    change 1 < ((Fintype.card (parameterResidueField z) : ℕ) : ℝ)
    exact_mod_cast Fintype.one_lt_card (α:=parameterResidueField z)
  have powers (m : ℕ) (hm : 0 < m) : alternatingRootPowers n m M.roots = alternatingRootPowers n m L.roots := by
    obtain ⟨E,y,e,deg,_⟩ := topWeightExtension_of_residueDegree z m hm
    simpa only [deg,alternatingRootPowers] using (M.trace E.carrier E.embedding y e).symm.trans (L.trace E.carrier E.embedding y e)
  exact alternatingRootPowers_topRoots_unique q M.roots L.roots hi cutM cutL M.weight L.weight powers

end DimensionGrowth
