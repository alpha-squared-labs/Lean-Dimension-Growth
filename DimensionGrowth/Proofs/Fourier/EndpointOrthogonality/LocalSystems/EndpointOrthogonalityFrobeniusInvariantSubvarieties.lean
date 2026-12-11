/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityMovingTopComponents
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusPartitionTrace

/-! Iterate the conjugate-intersection drop in arbitrary dimension. The
only pieces that can prevent a grid cutoff are Frobenius-invariant
geometrically irreducible subvarieties meeting the original mask densely. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
local notation "Ω" => Alg k
local notation "Pol" => Poly (Alg k) n
local notation "frobinv" => MvPolynomial.map (σ:=Fin n) (FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)).symm.toRingHom

/-- The dimension test applies to every geometrically prime closed
subvariety defined over the original field on which the mask is dense. -/
def invariantSubvarietyCutoff (S : Set (Vec (Alg k) n)) (d : ℕ) : Prop :=
  ∀ J : Ideal (Pol), J.IsPrime → J.comap (frobinv) = J →
    vanishingIdeal Ω (S ∩ zeroLocus Ω J) = J → ringKrullDim (Pol ⧸ J) ≤ d

private theorem cutoff_subset {S T : Set (Vec (Alg k) n)} {d : ℕ} (sub : T ⊆ S)
    (bound : invariantSubvarietyCutoff S d) : invariantSubvarietyCutoff T d := by
  intro J prime fixed dense
  apply bound J prime fixed
  refine le_antisymm (le_trans (vanishingIdeal_anti_mono (Set.inter_subset_inter_left _ sub)) dense.le) ?_
  exact fun p hp x hx ↦ hx.2 p hp

/-- On one arithmetic progression all extension points of the original
mask lie on a single closed set of dimension at most the prescribed
cutoff. Neither mask nor irreducible subvarieties require complexity bounds. -/
theorem exists_lowClosedSet_onProgression (S : Set (Vec (Alg k) n))
    (stable : ∀ (g : Alg k ≃ₐ[k] Alg k) x, extendVec g.toRingHom x ∈ S ↔ x ∈ S)
    (d : ℕ) (bound : invariantSubvarietyCutoff S d) :
    ∃ (m : ℕ) (J : Ideal (Pol)), 0 < m ∧ dimAtMost (zeroLocus Ω J) d ∧
      ∀ (v : ℕ) (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L]
        (j : L →ₐ[k] Alg k), Module.finrank k L=m*v+1 →
        ∀ x : Vec L n, extendVec j.toRingHom x ∈ S → extendVec j.toRingHom x ∈ zeroLocus Ω J := by
  classical
  suffices prove : ∀ r (S : Set (Vec (Alg k) n)),
      (∀ (g : Alg k ≃ₐ[k] Alg k) x, extendVec g.toRingHom x ∈ S ↔ x ∈ S) → invariantSubvarietyCutoff S d →
      affineDim S ≤ (d+r : ℕ) → ∃ (m : ℕ) (J : Ideal (Pol)), 0 < m ∧ dimAtMost (zeroLocus Ω J) d ∧
        ∀ (v : ℕ) (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L]
          (j : L →ₐ[k] Alg k), Module.finrank k L=m*v+1 →
          ∀ x : Vec L n, extendVec j.toRingHom x ∈ S → extendVec j.toRingHom x ∈ zeroLocus Ω J by
    exact prove n S stable bound (((affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ n)).trans
      (by exact_mod_cast (Nat.le_add_left n d)))
  intro r
  induction r with
  | zero =>
    intro S _ _ dim
    let J := vanishingIdeal Ω S
    have idJ : vanishingIdeal Ω (zeroLocus Ω J) = J :=
      (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le S)).antisymm (le_vanishingIdeal_zeroLocus J)
    have small : dimAtMost (zeroLocus Ω J) d := dimAtMost_of_affineDim_le _ (by
      unfold affineDim; rw [idJ]; exact dim)
    exact ⟨1,J,Nat.zero_lt_one,small,fun _ _ _ _ _ _ _ _ _ hx ↦ zeroLocus_vanishingIdeal_le S hx⟩
  | succ r ih =>
    intro S stable bound dim
    have fixed (J) (minJ : J ∈ (vanishingIdeal Ω S).minimalPrimes) (st : J.comap (frobinv) = J) :
        ringKrullDim (Pol ⧸ J) ≤ (d+r : ℕ) :=
      (bound J minJ.isPrime st (minimalComponent_intersection_ideal S J minJ)).trans
        (by exact_mod_cast Nat.le_add_right d r)
    obtain ⟨I,inst,C,σ,cover,moves,small⟩ := exists_lowConjugateComponentCover S stable (d+r) dim fixed
    let W (i : I) := C i ∩ C (σ i)
    let T := S ∩ ⋃ i,W i
    have forward (x : Vec Ω n) (hx : x∈T) : (fun j ↦ x j ^ Fintype.card k) ∈ T := by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.2
      exact ⟨(stable (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω) x).mpr hx.1,
        Set.mem_iUnion.mpr ⟨σ i,moves i x hi.1,moves (σ i) x hi.2⟩⟩
    have ds := polynomialPhase_definedOver_of_frobenius T (0 : Poly k n) forward
    let a := (Fintype.equivFin I).symm
    have inside : T ⊆ ⋃ j : Fin (Fintype.card I),W (a j) := by
      intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx.2
      obtain ⟨j,rfl⟩ := a.surjective i
      exact Set.mem_iUnion.mpr ⟨j,hi⟩
    have lo := dimAtMost_subset inside (dimAtMost_iUnion_fin (fun j ↦ W (a j)) (fun j ↦ (small (a j)).2))
    obtain ⟨m,J,pos,smallJ,keep⟩ := ih T (fun g x ↦ (ds g 0 x).1)
      (cutoff_subset (S:=S) (T:=T) Set.inter_subset_left bound) (affineDim_le_of_dimAtMost lo)
    refine ⟨orderOf σ*m,J,Nat.mul_pos (orderOf_pos _) pos,smallJ,?_⟩
    intro v L _ _ _ _ j degree x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover hx)
    have first := extensionPoint_mem_conjugateIntersection C σ moves j (m*v)
      (by simpa only [Nat.mul_assoc] using degree) i x hi
    exact keep (orderOf σ*v) L j (by simpa only [Nat.mul_assoc,Nat.mul_left_comm m (orderOf σ)] using degree)
      x ⟨hx,Set.mem_iUnion.mpr ⟨i,first⟩⟩

/-- The dimension of invariant irreducible subvarieties supporting the
original mask gives an absolute trace growth bound in arbitrary ambient
dimension, with an endpoint-dependent progression and constant. -/
theorem polynomialProgression_of_invariantSubvarietyCutoff (S : Set (Vec (Alg k) n))
    (stable : ∀ (g : Alg k ≃ₐ[k] Alg k) x, extendVec g.toRingHom x ∈ S ↔ x ∈ S)
    (d : ℕ) (bound : invariantSubvarietyCutoff S d) (p : Poly k n) (ψ : AddChar k ℂ) :
    PolynomialProgressionBound S p ψ ((residueSize k)^d) := by
  obtain ⟨m,J,pos,dim,keep⟩ := exists_lowClosedSet_onProgression S stable d bound
  obtain ⟨b,cx⟩ := zeroLocus_complexity J
  obtain ⟨D,nn,grid⟩ := polynomialTraceBound_of_geometricGrid _ cx dim
  refine ⟨m,0,D,pos,nn,?_⟩
  intro v _ L _ _ _ _ j deg
  have sizeL : residueSize L = residueSize k ^ (m*v+1) := by
    unfold residueSize
    rw [←deg,Module.card_eq_pow_finrank (K:=k) (V:=L),Nat.cast_pow]
  exact (grid L j S p ψ (keep v L j deg)).trans_eq (by rw [sizeL,←pow_mul,←pow_mul,Nat.mul_comm])

end DimensionGrowth.EndpointOrthogonality
