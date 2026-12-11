/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySingleParityPowers
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityNullaryProgressionTrace
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityNullaryProgressionTrace
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialFibreRealization

/-! On a ground-field polynomial phase, a geometric rank cutoff one
degree above the target and a bound on multiples of one splitting degree
imply the target bound over every finite extension. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EllipticArtinSchreier BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] [Fintype k]

/-- Only one extension and embedding need give the bound at each multiple
of the splitting degree. The conclusion uses the actual total geometric
rank and applies to every extension and embedding. -/
theorem polynomialPhase_allTraces_of_oneDegreeSplitGrowth (seed : EtaleData) (ι : Coeff →+* ℂ)
    {n : ℕ} (S : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (inf : S.Infinite)
    (desc : (polynomialPhase S P).definedOver) {b : ℕ} (size : (polynomialPhase S P).bounded b)
    (v : ℕ) (cut : ∀ i > v+1,
      ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank (polynomialPhase S P) ψ 0 i = 0)
    (m : ℕ) (hm : 0 < m) (N : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (growth : ∀ r ≥ N, ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra k L)
      (j : L →ₐ[k] Alg k), Module.finrank k L = m*r ∧
      ‖extensionSum (polynomialPhase S P) j ψ 0‖ ≤ C * (residueSize k ^ ((v:ℝ)/2)) ^ (m*r))
    (L : Type) [Field L] [Fintype L] [Algebra k L] (j : L →ₐ[k] Alg k) :
    ‖extensionSum (polynomialPhase S P) j ψ 0‖ ≤
      (∑ i ∈ Finset.range (2*n+1), ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank
        (polynomialPhase S P) ψ 0 i : ℕ) * (residueSize k ^ ((v:ℝ)/2)) ^ Module.finrank k L := by
  classical
  let A := polynomialPhase S P
  let t := (0 : Vec (Alg k) 0)
  have urep : represents (1 : Poly (Alg k) n) (A.domain t) (A.unit t) := fun _ _ ↦ map_one _
  obtain ⟨M⟩ := polynomialFibreSpectrum seed ι (polynomialFibreSpectra seed ι) A ψ odd desc size nt t inf
    (geometric P) 1 (fun _ _ ↦ rfl) urep
  have formula {F : Type} [Field F] [Fintype F] [Algebra k F] (e : F →ₐ[k] Alg k) :
      extensionSum A e ψ 0 = alternatingRootPowers n (Module.finrank k F) M.roots := by
    unfold alternatingRootPowers
    rw [← nullary_degree e]
    exact M.trace F e 0 (Subsingleton.elim _ _)
  let q := residueSize k
  have field : parameterResidueField t = ⊥ := by
    rw [parameterResidueField,Set.range_eq_empty,IntermediateField.adjoin_empty]
  have qeq : residueSize (parameterResidueField t) = q := by
    dsimp only [residueSize,q]
    exact_mod_cast Fintype.card_congr (((IntermediateField.equivOfEq field).trans
      (IntermediateField.botEquiv k (Alg k))).toEquiv)
  have hq : 1 ≤ q := by dsimp [q,residueSize]; exact_mod_cast Fintype.card_pos (α:=k)
  let R := q^((v:ℝ)/2)
  have pos : 0 < R := Real.rpow_pos_of_pos (zero_lt_one.trans_le hq) _
  let J := (i : Fin (2*n+1)) × (M.roots i : Type)
  let a (u : J) : ℂ := u.2
  let c (u : J) : ℂ := (-1:ℂ)^u.1.val
  have sum (d : ℕ) : (∑ u : J, c u * a u^d) = alternatingRootPowers n d M.roots := by
    change (∑ u : (i : Fin (2*n+1)) × (M.roots i : Type), _) = _
    rw [Fintype.sum_sigma,alternatingRootPowers,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ x : M.roots i.val, (-1:ℂ)^i.val * (x:ℂ)^d) = _
    rw [← Finset.mul_sum,Finset.sum_eq_multiset_sum]
    exact congrArg ((-1:ℂ)^i.val*·) (congrArg Multiset.sum (Multiset.map_univ (M.roots i) (·^d)))
  have bound (r : ℕ) (hr : N ≤ r) : ‖∑ u, c u * a u^(m*r)‖ ≤ C*R^(m*r) := by
    obtain ⟨F,_,_,_,e,deg,estimate⟩ := growth r hr
    rw [sum,←deg,←formula e,deg]
    exact estimate
  have single (u : J) (large : R < ‖a u‖) : c u = (-1:ℂ)^(v+1) := by
    have root : a u ∈ M.roots u.1.val := Multiset.count_pos.mp (Nat.zero_lt_of_lt u.2.2.isLt)
    have upper : u.1.val ≤ v+1 := by
      by_contra! high
      have empty := Multiset.card_eq_zero.mp ((M.card u.1.val).trans (cut u.1.val high))
      simp only [empty,Multiset.notMem_zero] at root
    have lower : v < u.1.val := by
      by_contra! low
      obtain ⟨w,hw,eq⟩ := M.weight u.1.val _ root
      rw [eq,qeq] at large
      apply large.not_ge
      apply Real.rpow_le_rpow_of_exponent_le hq
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast hw.trans (by exact_mod_cast low : (u.1.val:ℤ) ≤ v)
    exact congrArg ((-1:ℂ)^·) (by omega : u.1.val = v+1)
  have radius := rootRadius_of_singleSignSplitGrowth a c pos hc m hm N _ (pow_ne_zero _ (by norm_num)) single bound
  let d := Module.finrank k L
  have card : Fintype.card J = ∑ i ∈ Finset.range (2*n+1), (M.roots i).card := by
    rw [←Fin.sum_univ_eq_sum_range]
    simp [J,Fintype.card_sigma,Multiset.card_coe]
  rw [formula j,←sum]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _u : J, R^d := Finset.sum_le_sum fun u _ ↦ by
      simpa only [c,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using
        pow_le_pow_left₀ (norm_nonneg _) (radius u) d
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card]; simp only [M.card,A,t,d,R,q]

end DimensionGrowth.EndpointOrthogonality
