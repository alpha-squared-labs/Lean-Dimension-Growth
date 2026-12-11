/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityConjugateComponentGrid
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.ScalarInvariantTopComponents
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! Use the actual minimal primes of the original geometric mask. Moving
top components lose a dimension on the progression through the ground field. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
local notation "Ω" => Alg k
local notation "Φ" => FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
local notation "Pol" => Poly (Alg k) n
local notation "backFrob" => (MvPolynomial.map (σ:=Fin n) (Φ).symm.toRingHom)

omit [Fintype k] in
private theorem componentIntersection_dimension (P Q : Ideal (Pol)) (prime : P.IsPrime) (incomp : ¬ Q ≤ P)
    (d : ℕ) (upper : ringKrullDim (Pol ⧸ P) ≤ (d+1 : ℕ)) :
    dimAtMost (zeroLocus Ω P ∩ zeroLocus Ω Q) d := by
  let T := zeroLocus Ω P ∩ zeroLocus Ω Q
  let J := vanishingIdeal Ω T
  have below : P ≤ J := fun f hf x hx ↦ hx.1 f hf
  obtain ⟨f,hf,out⟩ := Set.not_subset.mp incomp
  have nonzero : Ideal.Quotient.mk P f ≠ 0 := fun e ↦ out (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have cut := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor below) (Ideal.Quotient.factor_surjective below)
    (mem_nonZeroDivisors_of_ne_zero nonzero)
    (show Ideal.Quotient.factor below (Ideal.Quotient.mk P f)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (fun x hx ↦ hx.2 f hf))
  rcases dimAtMost_of_affineDim_le T ((affineDim_mono (Set.subset_univ T)).trans_eq (affineDim_univ n)) with empty|⟨s,ds,_⟩
  · exact Or.inl empty
  · change affineDim T + 1 ≤ _ at cut
    rw [ds] at cut
    have step : s+1 ≤ d+1 := by exact_mod_cast cut.trans upper
    exact Or.inr ⟨s,ds,by exact_mod_cast (Nat.le_of_succ_le_succ step)⟩

/-- The conjugate-intersection cover from the minimal primes of the
geometric closure, with its Frobenius action and dimension drop. -/
theorem exists_lowConjugateComponentCover (S : Set (Vec (Alg k) n))
    (stable : ∀ (g : Alg k ≃ₐ[k] Alg k) x, extendVec g.toRingHom x ∈ S ↔ x ∈ S)
    (d : ℕ) (upper : affineDim S ≤ (d+1 : ℕ))
    (fixed : ∀ J ∈ (vanishingIdeal Ω S).minimalPrimes, J.comap (backFrob) = J →
      ringKrullDim (Pol ⧸ J) ≤ (d:ℕ)) :
    ∃ (I : Type) (_ : Fintype I) (C : I → Set (Vec (Alg k) n)) (σ : Equiv.Perm I),
      S ⊆ ⋃ i,C i ∧ (∀ i x, x ∈ C i → (fun j ↦ x j ^ Fintype.card k) ∈ C (σ i)) ∧
        ∀ i, (∃ b, complexity (C i ∩ C (σ i)) b) ∧ dimAtMost (C i ∩ C (σ i)) d := by
  classical
  let I := vanishingIdeal Ω S
  let M := I.minimalPrimes
  let : Fintype M := (I.finite_minimalPrimes_of_isNoetherianRing _).fintype
  let g := (Φ).symm
  let f := MvPolynomial.map (σ:=Fin n) g.toRingHom
  have onto : Function.Surjective f := (MvPolynomial.mapEquiv (Fin n) g.toRingEquiv).surjective
  have invI : I.comap f = I := by
    ext a
    constructor
    · intro h x hx
      have van := h (extendVec g.toRingHom x) ((stable g x).mpr hx)
      exact g.injective ((MvPolynomial.map_eval g.toRingHom x a).trans (van.trans (map_zero g).symm))
    · intro h x hx
      let z := extendVec g.symm.toRingHom x
      have back : extendVec g.toRingHom z = x := funext fun j ↦ g.apply_symm_apply (x j)
      have van := h z ((stable g.symm x).mpr hx)
      change eval x (MvPolynomial.map g.toRingHom a) = 0
      rw [←back]
      exact (MvPolynomial.map_eval g.toRingHom z a).symm.trans ((congrArg g van).trans (map_zero g))
  let act (J : M) : M := ⟨J.val.comap f,by
    change J.val.comap f ∈ I.minimalPrimes
    rw [←invI]
    exact Ideal.minimalPrimes_comap_of_surjective onto J.property⟩
  have inj : Function.Injective act := fun _ _ eq ↦ Subtype.ext (Ideal.comap_injective_of_surjective f onto (congrArg Subtype.val eq))
  let σ := Equiv.ofBijective act ((Finite.injective_iff_bijective).mp inj)
  let C (J : M) := zeroLocus Ω J.val
  have cover : S ⊆ ⋃ i,C i := by
    intro x hx
    obtain ⟨J,hJ,below⟩ := Ideal.exists_minimalPrimes_le (show I ≤ vanishingIdeal Ω {x} from
      vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx))
    exact Set.mem_iUnion.mpr ⟨⟨J,hJ⟩,fun a ha ↦ (mem_vanishingIdeal_singleton_iff x a).mp (below ha)⟩
  have moves (i : M) (x : Vec Ω n) (hit : x∈C i) : (fun j ↦ x j ^ Fintype.card k) ∈ C (σ i) := by
    intro a ha
    have van := hit (f a) ha
    let z := extendVec (Φ).toRingHom x
    have back : extendVec g.toRingHom z = x := funext fun j ↦ (Φ).symm_apply_apply (x j)
    apply g.injective
    change g (eval z a) = _
    have eq := MvPolynomial.map_eval g.toRingHom z a
    change g (eval z a) = eval (extendVec g.toRingHom z) (f a) at eq
    rw [back] at eq
    exact eq.trans (van.trans (map_zero g).symm)
  refine ⟨M,inferInstance,C,σ,cover,moves,?_⟩
  intro i
  obtain ⟨a,ca⟩ := zeroLocus_complexity i.val
  obtain ⟨b,cb⟩ := zeroLocus_complexity (σ i).val
  refine ⟨⟨_,ca.inter cb⟩,?_⟩
  by_cases same : σ i=i
  · have idJ : i.val.comap f = i.val := congrArg Subtype.val same
    have dim := fixed i.val i.property idJ
    apply dimAtMost_subset Set.inter_subset_left
    apply dimAtMost_of_affineDim_le (C i)
    change ringKrullDim (Pol ⧸ vanishingIdeal Ω (zeroLocus Ω i.val)) ≤ _
    rw [vanishingIdeal_zeroLocus_eq_radical,i.property.isPrime.radical]
    exact dim
  · have sep : ¬ (σ i).val ≤ i.val := fun le ↦ same (Subtype.ext (le.antisymm (i.property.2 (σ i).property.1 le)))
    exact componentIntersection_dimension i.val (σ i).val i.property.isPrime sep d
      ((ringKrullDim_le_of_surjective (Ideal.Quotient.factor i.property.le) (Ideal.Quotient.factor_surjective _)).trans upper)

/-- If the whole mask has dimension at most d+1 and each geometric
component fixed by arithmetic Frobenius has dimension at most d, the
actual extension sums grow at most as |k|^(dr) on one progression
through r=1, for every polynomial and additive character. -/
theorem polynomialProgression_of_movingTopComponents (S : Set (Vec (Alg k) n))
    (stable : ∀ (g : Alg k ≃ₐ[k] Alg k) x, extendVec g.toRingHom x ∈ S ↔ x ∈ S)
    (d : ℕ)
    (upper : affineDim S ≤ (d+1 : ℕ))
    (fixed : ∀ J ∈ (vanishingIdeal Ω S).minimalPrimes, J.comap (backFrob) = J →
      ringKrullDim (Pol ⧸ J) ≤ (d:ℕ))
    (p : Poly k n) (ψ : AddChar k ℂ) : PolynomialProgressionBound S p ψ ((residueSize k)^d) := by
  obtain ⟨I,inst,C,σ,cover,moves,small⟩ := exists_lowConjugateComponentCover S stable d upper fixed
  exact polynomialProgression_of_conjugateIntersections C σ moves S cover p ψ d small

end DimensionGrowth.EndpointOrthogonality
