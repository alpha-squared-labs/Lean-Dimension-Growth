/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusPartitionTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointProgressionBound
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusPartitionTrace
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointProgressionBound

/-! On a Frobenius-permuted partition of the original scalar domain
one needs a degree or dimension estimate only on the fixed cells. -/

public noncomputable section
open Module
namespace DimensionGrowth.EndpointOrthogonality
variable {k : Type} [Field k] [Fintype k]

/-- Forward invariance under the arithmetic Frobenius on geometric
points is enough to descend the mask of a ground-field polynomial. -/
theorem polynomialPhase_definedOver_of_frobenius {n : ℕ} (S : Set (Vec (Alg k) n)) (P : Poly k n)
    (forward : ∀ x ∈ S, (fun j ↦ x j ^ Fintype.card k) ∈ S) : (polynomialPhase S P).definedOver := by
  have action (g : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) n) (hx : x∈S) : extendVec g.toRingHom x ∈ S := by
    let F := Deligne.parameterResidueField x
    let y := Deligne.residueParameter x
    obtain ⟨a,eq⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k F).2 (g.restrictNormal F)
    have orbit : extendVec g.toRingHom x = fun i ↦ x i ^ (Fintype.card k ^ a.val) := by
      funext i
      change g (x i) = _
      have e := (g.restrictNormal_commutes F (y i)).symm
      rw [←eq,AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at e
      exact e.trans (map_pow _ _ _)
    have iter (v : ℕ) : (fun i ↦ x i ^ (Fintype.card k ^ v)) ∈ S := by
      induction v with
      | zero => simpa using hx
      | succ v ih => simpa only [pow_succ (Fintype.card k),pow_mul] using forward _ ih
    rw [orbit]
    exact iter _
  apply polynomialPhase_definedOver
  intro g x
  refine ⟨fun hx ↦ ?_,action g x⟩
  have back : extendVec g.symm.toRingHom (extendVec g.toRingHom x) = x := funext fun i ↦ g.symm_apply_apply (x i)
  exact back ▸ action g.symm _ hx

/-- All extension sums of a fixed phase have the asserted rate once its
actual geometric degrees are bounded. Its own total rank is an allowed
prefactor, without a uniformity condition on the complexity of this piece. -/
theorem polynomialProgressionBound_of_rank (H : EtaleData) (trace : Claim.traceAndWeights H)
    {n : ℕ} (S : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (ds : (polynomialPhase S P).definedOver) (size : ∃ b, (polynomialPhase S P).bounded b)
    (u : ℕ) (cutoff : ∀ i > u, H.rank (polynomialPhase S P) ψ 0 i = 0) :
    PolynomialProgressionBound S P ψ (residueSize k ^ ((u:ℝ)/2)) := by
  classical
  let A := polynomialPhase S P
  let T := Finset.range (2*n+1)
  let C := ∑ i ∈ T, H.rank A ψ 0 i
  refine ⟨1,0,(C:ℝ),by decide,Nat.cast_nonneg _,?_⟩
  intro v _ L _ _ _ _ j deg
  have zero : extendVec j.toRingHom (0 : Vec L 0)=0 := Subsingleton.elim _ _
  obtain ⟨roots,formula⟩ := trace k 0 n A ψ odd ds size nt L j 0
  have card (i : ℕ) := (roots i).1.trans (congrArg (fun z ↦ H.rank A ψ z i) zero)
  have high (i : ℕ) (_ : i∈T) (hi : u < i) : H.eigenvalues A ψ j 0 i = 0 :=
    Multiset.card_eq_zero.mp ((card i).trans (cutoff i hi))
  have one : 1 ≤ residueSize L := by
    change (1:ℝ) ≤ (Fintype.card L : ℝ)
    exact_mod_cast Fintype.card_pos (α:=L)
  have sz : residueSize L = residueSize k ^ (1*v+1) := by
    unfold residueSize
    rw [←deg,Module.card_eq_pow_finrank (K:=k) (V:=L),Nat.cast_pow]
  rw [formula]
  have est := weightedFrobeniusTrace_bound T (H.eigenvalues A ψ j 0) _ one u high (fun i _ ↦ (roots i).2.1)
  rw [sz,←Real.rpow_pow_comm (show 0 ≤ residueSize k by unfold residueSize; positivity)] at est
  simpa only [card,C] using est

variable {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool) (ψ : AddChar k ℂ)
    {I : Type} [Fintype I] (cell : I → Set (Vec (Alg k) (2+n))) (σ : Equiv.Perm I)
    (union : E.originalScalarDomain h pair=⋃ i,cell i)
    (disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (moves : ∀ i x, x ∈ cell i → (fun j ↦ x j ^ Fintype.card k) ∈ cell (σ i))

include union disjoint moves in
/-- Translates independently certified fixed-cell ranks into the original
endpoint progression, including partitions without any fixed piece. -/
theorem originalProgression_of_fixedCellRanks (H : EtaleData) (trace : Claim.traceAndWeights H)
    (odd : ringChar k≠2) (nt : ψ≠1) (u : ℕ)
    (fixed : ∀ i : {i // σ i=i}, let A := polynomialPhase (cell i.val) (E.originalScalarPolynomial h l)
      (∃ b, A.bounded b) ∧ ∀ q > 2*f+u, H.rank A ψ 0 q = 0) :
    E.HasProgressionTraceBound ψ h l pair u := by
  apply polynomialProgressionBound_of_fixedCells cell σ disjoint moves _ union
  intro i
  obtain ⟨size,cut⟩ := fixed i
  have ds := polynomialPhase_definedOver_of_frobenius (cell i.val) (E.originalScalarPolynomial h l)
    (fun x hx ↦ i.property ▸ moves i.val x hx)
  have rate : ((2*f+u:ℕ):ℝ)/2=(f:ℝ)+(u:ℝ)/2 := by push_cast; ring
  simpa only [rate] using polynomialProgressionBound_of_rank H trace (cell i.val)
    (E.originalScalarPolynomial h l) ψ odd nt ds size (2*f+u) cut

include union disjoint moves in
/-- Dimension at most f+floor(u/2) of the Frobenius-fixed original cells
suffices. Moving cells may have arbitrary dimension and cohomology. -/
theorem originalProgression_of_fixedCellDimension (seed : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ) (trace : Claim.traceAndWeights (seed.withGeometricRanks ι))
    (odd : ringChar k≠2) (nt : ψ≠1) (u : ℕ)
    (fixed : ∀ i : {i // σ i=i}, (∃ b, complexity (cell i.val) b) ∧ dimAtMost (cell i.val) (↑(f+u/2 : ℕ))) :
    E.HasProgressionTraceBound ψ h l pair u := by
  apply originalProgression_of_fixedCellRanks E h l pair ψ cell σ union disjoint moves _ trace odd nt u
  intro i
  obtain ⟨⟨b,cx⟩,dim⟩ := fixed i
  let P := geometric (E.originalScalarPolynomial h l)
  obtain ⟨B,sz⟩ := geometricPolynomialPhase_bounded (2+n) b P.totalDegree
  refine ⟨⟨B,sz k (cell i.val) P cx le_rfl⟩,?_⟩
  intro q hi
  change (seed.withGeometricRanks ι).rank (geometricPolynomialPhase (cell i.val) P) ψ 0 q = 0
  rw [geometricRanks_polynomial (cell i.val) P ⟨b,cx⟩ seed odd ι ψ q]
  have z := geometricPolynomialCompactModule_above_dimension (cell i.val) P ⟨b,cx⟩ odd ι ψ dim
    (show 2*(f+u/2)<q by omega)
  have := ModuleCat.isZero_iff_subsingleton.mp z
  exact finrank_zero_of_subsingleton

/-- The constant and residue-characteristic threshold depend only on the
original endpoint budget, even if the number or complexities of the fixed
cells are not bounded across endpoints. -/
theorem nonsplitOrthogonality_at_fixedCellDimensions (seed : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ) (trace : Claim.traceAndWeights (seed.withGeometricRanks ι))
    (betti : Claim.uniformBetti (seed.withGeometricRanks ι)) (b : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (n f t : ℕ) (E : Endpoint k n f t), n ≤ b → complexity E.openSet b →
      ∀ (ψ : AddChar k ℂ) (h l : Vec k n) (pair : Bool) (u : ℕ), ψ≠1 →
      ∀ (I : Type) [Fintype I] (cell : I → Set (Vec (Alg k) (2+n))) (σ : Equiv.Perm I),
      E.originalScalarDomain h pair=⋃ i,cell i →
      (∀ i j, i≠j → Disjoint (cell i) (cell j)) →
      (∀ i x, x∈cell i → (fun j ↦ x j ^ Fintype.card k) ∈ cell (σ i)) →
      (∀ i : {i // σ i=i}, (∃ c, complexity (cell i.val) c) ∧ dimAtMost (cell i.val) (↑(f+u/2 : ℕ))) →
      ‖E.original ψ h l pair‖ ≤ C*residueSize k^((f:ℝ)-(if pair then 2 else 1)+u/2) := by
  obtain ⟨p,C,pos,arithmetic⟩ := nonsplitOrthogonality_at_progressionEndpoints seed ι betti b
  refine ⟨max p 2,C,pos,?_⟩
  intro k _ _ good n f t E arity size ψ h l pair u nt I _ cell σ union disjoint moves fixed
  exact arithmetic k ((le_max_left ..).trans_lt good) n f t E arity size ψ h l pair u nt
    (originalProgression_of_fixedCellDimension E h l pair ψ cell σ union disjoint moves seed ι trace (by omega) nt u fixed)

end DimensionGrowth.EndpointOrthogonality
