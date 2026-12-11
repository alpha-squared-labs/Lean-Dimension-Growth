/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySingleDegreeTraceDescent
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization
import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidueExtensions
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightTrace

/-! Recovering the original trace from the last weight of a marked
geometric presentation of the same polynomial fibre. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open Deligne

theorem markedPolynomialFibre_allTraces {k : Type} [Field k] [Fintype k] {n p b d : ℕ}
    (A : Phase k p n) (z : Vec (Alg k) p) (S : Set (Vec (Alg k) n)) (P : Poly k n)
    (same : A.geometricFibre z=polynomialPhase S P) (inf : S.Infinite)
    (size : A.bounded b) (desc : A.definedOver) (small : (polynomialPhase S P).bounded d)
    (ground : (polynomialPhase S P).definedOver) (ψ : AddChar k ℂ) (odd : ringChar k≠2) (nt : ψ≠1)
    (v : ℕ) (cut : ∀ i>v+1,referenceEtale.rank A ψ z i=0)
    (off : referenceEtale.weightRank A ψ z (v+1) ((v+1:ℕ):ℤ)=0)
    (E : Type) [Field E] [Fintype E] [Algebra k E] (ι : E →ₐ[k] Alg k) :
    ‖extensionSum (polynomialPhase S P) ι ψ 0‖ ≤
      (∑ i ∈ Finset.range (2*n+1), referenceEtale.rank A ψ z i : ℕ)*
      (residueSize k^((v:ℝ)/2))^finrank k E := by
  let K := parameterResidueField z
  let m := finrank k K
  let G := polynomialPhase S P
  let B : ℕ := ∑ i ∈ Finset.range (2*n+1), referenceEtale.rank A ψ z i
  have rank (i : ℕ) : referenceEtale.rank A ψ z i=referenceEtale.rank G ψ 0 i :=
    (referenceEtale_geometricFibreRanks k p n A ψ z i).trans (congrArg (fun T ↦ referenceEtale.rank T ψ 0 i) same)
  simp_rw [rank]
  apply EndpointOrthogonality.polynomialPhase_allTraces_of_oneDegreeSplitGrowth referenceEtaleGraphSeed geometricCoefficientEmbedding
    S P ψ odd nt inf ground small v (fun i hi ↦ (rank i).symm.trans (cut i hi)) m
    (Module.finrank_pos (R:=k) (M:=K)) 1 B (Nat.cast_nonneg _) _ E ι
  intro j hj
  obtain ⟨L,x,lift,_,sz⟩ := topWeightExtension_of_residueDegree z j hj
  have degree : finrank k L.carrier=m*j := by
    apply Nat.pow_right_injective (Fintype.one_lt_card (α:=k))
    have tower : Fintype.card L.carrier=Fintype.card K ^ j := by
      change (Fintype.card L.carrier:ℝ)=(Fintype.card K:ℝ)^j at sz
      exact_mod_cast sz
    calc
      _ = Fintype.card L.carrier := Module.card_eq_pow_finrank.symm
      _ = Fintype.card K^j := tower
      _ = _ := by
        change Fintype.card K^j=Fintype.card k^(m*j)
        rw [Module.card_eq_pow_finrank (K:=k) (V:=K),pow_mul]
  refine ⟨L.carrier,inferInstance,inferInstance,inferInstance,L.embedding,degree,?_⟩
  have tr : extensionSum A L.embedding ψ x=extensionSum G L.embedding ψ 0 := by
    rw [show G=A.geometricFibre z from same.symm]
    unfold extensionSum
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [Phase.geometricFibre]
    rw [lift]
    by_cases on : extendVec L.embedding.toRingHom y∈A.domain z <;> simp only [on,ite_true,ite_false]
  have roots := ((Deligne.referenceEtale_traceAndWeights k p n A ψ odd desc ⟨b,size⟩ nt L.carrier L.embedding x).1 (v+1)).2.2.1 ((v+1:ℕ):ℤ)
  rw [lift] at roots
  have filtered := Multiset.card_eq_zero.mp (roots.symm.trans off)
  simp only [Int.cast_natCast] at filtered
  have bound := extensionSum_topWeight_error referenceEtale Deligne.referenceEtale_traceAndWeights A ψ odd desc
    ⟨b,size⟩ nt L.embedding x (v+1) (lift ▸ cut)
  rw [lift,topWeightTrace,filtered,Multiset.sum_zero,mul_zero,zero_sub,norm_neg,tr] at bound
  have card : residueSize L.carrier=residueSize k^(m*j) := by
    unfold residueSize
    rw [Module.card_eq_pow_finrank (K:=k) (V:=L.carrier),degree,Nat.cast_pow]
  have nn : 0≤residueSize k := Nat.cast_nonneg _
  rw [card,show (((v+1:ℕ):ℝ)-1)/2=(v:ℝ)/2 by push_cast;ring,
    ←Real.rpow_natCast_mul nn,mul_comm ((m*j:ℕ):ℝ),Real.rpow_mul_natCast nn] at bound
  exact bound

end DimensionGrowth
