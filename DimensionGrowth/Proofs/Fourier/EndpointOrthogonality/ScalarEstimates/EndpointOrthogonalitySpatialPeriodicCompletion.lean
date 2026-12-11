/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySpatialLineCancellation
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityScalarLevelProgression
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityScalarLevelProgression
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusPartitionTrace

/-! A spatial scalar level need not itself have a translation period.
Completing it by a lower-dimensional boundary to a periodic mask leaves
exactly the negative of the boundary trace at a detected frequency. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}
local notation "Ω" => Alg k

/-- A larger invariant mask with a full line of nonorthogonal periods.
The deleted boundary is tested on Frobenius-fixed subvarieties, which
can have smaller dimension than its geometric closure. -/
def spatialPeriodicCompletion (S : Set (Vec Ω n)) (l : Vec k n) (e : ℕ) : Prop :=
  ∃ U : Set (Vec Ω n), S⊆U ∧
    (∀ (g : Ω ≃ₐ[k] Ω) x,extendVec g.toRingHom x∈U ↔ x∈U) ∧
    extendVec (algebraMap k Ω) l∉coordinateAnnihilator (spatialPeriods U) ∧
    invariantSubvarietyCutoff (U \ S) e

/-- Exact spatial complement identity on the original extension and
character. Only the completion is assumed periodic. -/
theorem spatialTrace_eq_neg_boundary (S U : Set (Vec Ω n)) (sub : S⊆U) (l : Vec k n)
    (line : spatialLineCancellation U l)
    {L : Type} [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Ω)
    (ψ : AddChar k ℂ) (nt : ψ≠1) :
    extensionSum (polynomialPhase S (linForm l)) j ψ 0=
      -extensionSum (polynomialPhase (U \ S) (linForm l)) j ψ 0 := by
  classical
  apply eq_neg_of_add_eq_zero_left
  rw [←spatialTrace_zero_of_line U l line j ψ nt]
  simp only [polynomialPhase_extensionSum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases inside : extendVec j.toRingHom x∈S
  · simp only [Set.mem_sdiff,inside,sub inside,not_true_eq_false,and_false,ite_false,ite_true,add_zero]
  · simp only [Set.mem_sdiff,inside,not_false_eq_true,and_true,ite_false,zero_add]

/-- Puncturing affine space destroys all line periods of the level
itself, yet its Fourier trace at any nonzero frequency is exactly −1
in every finite extension. -/
theorem spatialTrace_puncturedSpace (l : Vec k n) (nonzero : l≠0)
    {L : Type} [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Ω)
    (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let S := ({0}ᶜ : Set (Vec Ω n))
    spatialPeriods S=⊥ ∧ extensionSum (polynomialPhase S (linForm l)) j ψ 0= -1 := by
  classical
  intro S
  constructor
  · apply le_antisymm _ bot_le
    intro v hv
    change v=0
    by_contra nv
    have zero : (0:Vec Ω n)∈S := (hv 1 0).mp (by simpa [S] using nv)
    exact (Set.notMem_compl_iff.mpr (Set.mem_singleton _)) zero
  have nontrivial : ∃ i,l i≠0 := by
    by_contra! all
    exact nonzero (funext all)
  obtain ⟨i,hi⟩ := nontrivial
  have pairing : dot l (Pi.single i 1)=l i := dotProduct_single_one l i
  have line : spatialLineCancellation (Set.univ : Set (Vec Ω n)) l :=
    ⟨Pi.single i 1,fun z ↦ hi (pairing.symm.trans z),fun _ _ ↦ Iff.rfl⟩
  have split := spatialTrace_eq_neg_boundary S Set.univ (Set.subset_univ _) l line j ψ nt
  have cut : Set.univ \ S=({0} : Set (Vec Ω n)) := by simp [S]
  rw [split,cut,polynomialPhase_extensionSum]
  congr 1
  have zero (x : Vec L n) : extendVec j.toRingHom x=0 ↔ x=0 := by
    constructor
    · intro h
      exact funext fun a ↦ j.injective (show j (x a)=j 0 from (congrFun h a).trans (map_zero j).symm)
    · rintro rfl
      exact funext fun _ ↦ map_zero j
  simp only [Set.mem_singleton_iff,zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [linForm]

/-- An arbitrarily large spatial level inherits its boundary's
arithmetic growth rate from a periodic completion. -/
theorem spatialProgression_of_periodicCompletion (S : Set (Vec Ω n))
    (stable : ∀ (g : Ω ≃ₐ[k] Ω) x,extendVec g.toRingHom x∈S ↔ x∈S)
    (l : Vec k n) (e : ℕ) (good : spatialPeriodicCompletion S l e) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    PolynomialProgressionBound S (linForm l) ψ (residueSize k^e) := by
  obtain ⟨U,sub,desc,off,cut⟩ := good
  have boundary (g : Ω ≃ₐ[k] Ω) (x : Vec Ω n) :
      extendVec g.toRingHom x∈U \ S ↔ x∈U \ S := by simp only [Set.mem_sdiff,desc,stable]
  obtain ⟨m,N,D,pos,nn,bound⟩ := polynomialProgression_of_invariantSubvarietyCutoff
    (U \ S) boundary e cut (linForm l) ψ
  refine ⟨m,N,D,pos,nn,?_⟩
  intro v hv L _ _ _ _ j degree
  rw [spatialTrace_eq_neg_boundary S U sub l (spatialLineCancellation_of_frequency_outside U desc l off) j ψ nt,norm_neg]
  exact bound v hv L j degree

/-- Remove a spatial scalar term by exact vanishing, bound it by its
own invariant dimension, or bound it by a periodic completion. All
bounds are combined on one progression of the original trace. -/
theorem originalProgression_of_periodicCompletions (E : Endpoint k n f t) (h l : Vec k n)
    (pair : Bool) (u : ℕ) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (good : ∀ T ∈ scalarLevelTerms E h pair, let S := scalarLevelSet E h pair T.2.2
      (∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Ω),
        extensionSum (polynomialPhase S (linForm l)) j ψ 0=0) ∨
      ∃ e : ℕ,T.2.1+e≤f+u/2 ∧ (invariantSubvarietyCutoff S e ∨ spatialPeriodicCompletion S l e)) :
    E.HasProgressionTraceBound ψ h l pair u := by
  let d := f+u/2
  apply originalProgression_of_integralGrowth
  apply originalProgression_of_scalarTermRates E h l pair ψ nt
  intro T member
  let S := scalarLevelSet E h pair T.2.2
  rcases good T member with zero|⟨e,small,cut|completion⟩
  · exact termBound E h l pair d ψ T (Or.inl zero)
  · exact termBound E h l pair d ψ T (Or.inr ⟨e,small,cut⟩)
  obtain ⟨m,N,D,pos,nn,bound⟩ := spatialProgression_of_periodicCompletion S
    (scalarLevelSet_invariant E h pair T.2.2) l e completion ψ nt
  let C := ‖(T.1:ℂ)‖
  refine ⟨m,N,C*D,pos,mul_nonneg (norm_nonneg _) nn,?_⟩
  intro v hv L _ _ _ _ j degree
  let r := m*v+1
  have card : residueSize L=residueSize k^r := by
    unfold residueSize r
    rw [←degree,Module.card_eq_pow_finrank (K:=k) (V:=L),Nat.cast_pow]
  have power : residueSize L^T.2.1=(residueSize k^T.2.1)^r := by rw [card,←pow_mul,←pow_mul,Nat.mul_comm]
  have one : 1≤residueSize k := by change (1:ℝ)≤(Fintype.card k:ℝ); exact_mod_cast Fintype.card_pos (α:=k)
  calc
    _ = C*residueSize L^T.2.1*‖extensionSum (polynomialPhase S (linForm l)) j ψ 0‖ := by simp [C,S,residueSize]
    _ ≤ C*residueSize L^T.2.1*(D*(residueSize k^e)^r) := mul_le_mul_of_nonneg_left (bound v hv L j degree)
      (mul_nonneg (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    _ = (C*D)*(residueSize k^(T.2.1+e))^r := by rw [power,pow_add (residueSize k) T.2.1 e,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one small) r)
      (mul_nonneg (norm_nonneg _) nn)

end DimensionGrowth.EndpointOrthogonality
