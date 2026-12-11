/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.DilationCoprimeHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-! A translated affine chart gains Bᵈ in coefficient height while all
original integral points have relative projective height O(B).
The rational prime and the translation serve both estimates. -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth

theorem fixedDegreeAffine_exactDilation (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ M ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∀ (f : Poly K (n+1)) (B : ℝ), 2≤B → f.totalDegree≤d →
      homogeneousComponent d f≠0 → ∃ (l : K) (nl : l≠0) (a : Vec K (n+1)),
        B^d ≤ C*coeffHeight (dilatedHomogenization f d l a) ∧
        ∀ x∈integralBox K (n+1) B, (dilationPoint a nl x).mulHeight ≤ M*B := by
  obtain ⟨D,one,integral⟩ := dilation_affineIntegralModel K
  obtain ⟨C,cOne,height⟩ := dilation_exactCoefficientHeight K (n+1) d
  let k := finrank ℚ K
  let L := finrank ℤ (𝓞 K)*d
  let N := ⌈D⌉₊+L+1
  let H := 2*((N:ℝ)+2)
  have hOne : 1≤H := by dsimp only [H]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  refine ⟨H^k,one_le_pow₀ hOne,C,cOne,?_⟩
  intro f B big deg top
  obtain ⟨Q,s,model,nonzero,norm⟩ := integral f (fun eq ↦ top (by rw [eq,map_zero]))
  have nQ : (affineCoefficientIdeal Q).absNorm≤⌈D⌉₊ := by exact_mod_cast norm.trans (Nat.le_ceil D)
  have degQ : Q.totalDegree≤d := by
    have same : (map (algebraMap (𝓞 K) K) Q).totalDegree=Q.totalDegree := by
      simp only [totalDegree,support_map_of_injective Q RingOfIntegers.coe_injective]
    rw [←same,model]
    exact (totalDegree_smul_le ..).trans deg
  let R := B^((k:ℝ)⁻¹)
  have hR : 1≤R := Real.one_le_rpow (by linarith : 1≤B) (by positivity)
  have rPos := zero_lt_one.trans_le hR
  have power : R^k=B := Real.rpow_inv_natCast_pow (by linarith) (finrank_pos (R:=ℚ) (M:=K)).ne'
  obtain ⟨p,prime,large,small⟩ := Nat.exists_prime_lt_and_le_two_mul (N+⌈R⌉₊) (by dsimp [N]; omega)
  have gridSize : L<p := by dsimp [N] at large; omega
  have normSmall : (affineCoefficientIdeal Q).absNorm<p := by dsimp [N] at large; omega
  have low : R≤(p:ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (show ⌈R⌉₊≤p by omega))
  have cap : (p:ℝ)≤H*R := by
    have le : (p:ℝ)≤2*((N:ℝ)+⌈R⌉₊) := by exact_mod_cast small
    have nBound := le_mul_of_one_le_right (Nat.cast_nonneg N : 0≤(N:ℝ)) hR
    dsimp only [H]
    linarith only [le,Nat.ceil_lt_add_one rPos.le,nBound,hR]
  obtain ⟨u,avoid⟩ := affineDilation_commonUnitValue K n d p prime Q degQ nonzero normSmall gridSize
  let a (i : Fin (n+1)) : 𝓞 K := ((u i).val:𝓞 K)
  let A (i : Fin (n+1)) : K := (a i:K)
  have coprime := dilation_isCoprime_of_avoids prime (eval a Q) avoid
  have np : (p:K)≠0 := Nat.cast_ne_zero.mpr prime.ne_zero
  refine ⟨p,np,A,(pow_le_pow_left₀ (by linarith : 0≤B) (power ▸ pow_le_pow_left₀ rPos.le low k) d).trans
    (height f Q s model deg top p prime.ne_zero a coprime),?_⟩
  intro x boxed
  let z := dilationVector A x (p:K)
  have entries (i : Fin ((n+1)+1)) : IsIntegral ℤ (z i) ∧ ∀ v : InfinitePlace K, v (z i)≤H*R := by
    cases i using Fin.addCases with
    | left i =>
      simp only [z,dilationVector,Fin.append_left,Pi.sub_apply]
      refine ⟨(boxed.1 i).sub (a i).property,fun v ↦ (v.val.sub_le_add _ _).trans ?_⟩
      have xBound : v (x i)≤R := le_of_pow_le_pow_left₀ (finrank_pos (R:=ℚ) (M:=K)).ne' rPos.le
        ((boxed.2 i v).trans_eq power.symm)
      have aBound : v (A i)≤(N:ℝ) := by
        change v (((u i).val:ℕ):K)≤(N:ℝ)
        rw [v.map_natCast]
        exact_mod_cast (show (u i).val≤N by have := (u i).isLt; dsimp only [N,L] at *; omega)
      have nBound := le_mul_of_one_le_right (Nat.cast_nonneg N : 0≤(N:ℝ)) hR
      exact (add_le_add xBound aBound).trans (by
        dsimp only [H]
        linarith only [nBound,rPos,show 0≤(N:ℝ)*R from mul_nonneg (Nat.cast_nonneg _) rPos.le])
    | right i =>
      simp only [z,dilationVector,Fin.append_right]
      exact ⟨isIntegral_natCast _,fun v ↦ (v.map_natCast _).le.trans cap⟩
  let y (i) : 𝓞 K := ⟨z i,(entries i).1⟩
  rw [dilationPoint,Projectivization.mulHeight_mk]
  exact (tupleHeight_le_house y (one_le_mul_of_one_le_of_one_le hOne hR)
    (fun i v ↦ (entries i).2 v)).trans_eq (by rw [mul_pow,power])

end DimensionGrowth
