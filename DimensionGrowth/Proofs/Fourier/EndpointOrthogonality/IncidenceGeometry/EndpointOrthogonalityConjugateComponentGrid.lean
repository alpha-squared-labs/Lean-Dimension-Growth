/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityFixedCellEndpointBounds
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFrobeniusPartitionTrace

/-! An overlapping Frobenius-permuted cover of the original domain.
On degrees congruent to one every contributing point belongs both to an
original member and its Frobenius conjugate. Count the intersections over
the embedded finite field without choosing charts over that field. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
local notation "Ω" => Alg k

omit [Fintype k] in
/-- A single geometric set bounds the trace on any mask whose rational
points in the chosen extension lie there. It need not descend to that field. -/
theorem polynomialTraceBound_of_geometricGrid (T : Set (Vec (Alg k) n)) {b d : ℕ}
    (cx : complexity T b) (dim : dimAtMost T d) :
    ∃ C ≥ (0:ℝ), ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L]
      (j : L →ₐ[k] Alg k) (S : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ),
      (∀ x : Vec L n, extendVec j.toRingHom x ∈ S → extendVec j.toRingHom x ∈ T) →
      ‖extensionSum (polynomialPhase S P) j ψ 0‖ ≤ C*(residueSize L)^d := by
  classical
  obtain ⟨D,grid⟩ := constructibleGrid_bound b n
  refine ⟨max D 0,le_max_right ..,?_⟩
  intro L _ _ _ _ j S P ψ inside
  let e : L ↪ Ω := ⟨_,j.injective⟩
  let G := (Finset.univ : Finset L).map e
  let F := Finset.univ.filter (fun x : Vec L n ↦ extendVec j.toRingHom x ∈ S)
  let coord : Vec L n ↪ Vec Ω n := ⟨extendVec j.toRingHom, fun x y eq ↦ funext (fun i ↦ j.injective (congrFun eq i))⟩
  have bound := grid Ω T (fun _ ↦ G) d (Fintype.card L) Fintype.card_pos cx dim (fun _ ↦ by simp [G])
  have inj : (F.map coord : Set (Vec Ω n)) ⊆ T ∩ gridSet (fun _ ↦ G) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    refine ⟨inside y (Finset.mem_filter.mp hy).2,fun i ↦ ?_⟩
    exact Finset.mem_map.mpr ⟨y i,Finset.mem_univ _,rfl⟩
  have count : F.card ≤ (T ∩ gridSet (fun _ ↦ G)).ncard := by simpa using Set.ncard_le_ncard inj bound.1
  rw [polynomialPhase_extensionSum]
  calc
    _ ≤ ∑ x : Vec L n, if extendVec j.toRingHom x ∈ S then (1:ℝ) else 0 := by
      apply (norm_sum_le ..).trans
      exact Finset.sum_le_sum fun x _ ↦ by split_ifs <;> simp [AddChar.norm_apply]
    _ = (F.card:ℝ) := by rw [← Finset.sum_filter]; simp [F]
    _ ≤ _ := (Nat.cast_le.mpr count).trans (bound.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))

variable {I : Type} [Fintype I] (C : I → Set (Vec (Alg k) n)) (σ : Equiv.Perm I)
    (moves : ∀ i x, x ∈ C i → (fun j ↦ x j ^ Fintype.card k) ∈ C (σ i))

include moves in
omit [Fintype I] in
/-- Exact pointwise containment at the unsplit Frobenius residue class,
even when the conjugate components or charts meet. -/
theorem extensionPoint_mem_conjugateIntersection {L : Type} [Field L] [Fintype L] [Algebra k L]
    [FiniteDimensional k L] (j : L →ₐ[k] Alg k) (v : ℕ) (deg : Module.finrank k L = orderOf σ*v+1)
    (i : I) (x : Vec L n) (hit : extendVec j.toRingHom x ∈ C i) :
    extendVec j.toRingHom x ∈ C i ∩ C (σ i) := by
  let r := Module.finrank k L
  have act : σ^r = σ := by rw [show r=orderOf σ*v+1 from deg,pow_succ,pow_mul,pow_orderOf_eq_one,one_pow,one_mul]
  have fixed : (fun a ↦ (extendVec j.toRingHom x a) ^ (Fintype.card k ^ r)) = extendVec j.toRingHom x := by
    funext a
    change j (x a) ^ (Fintype.card k ^ Module.finrank k L) = j (x a)
    rw [←Module.card_eq_pow_finrank,←map_pow,FiniteField.pow_card]
  have h := movePow C σ moves r i _ hit
  rw [fixed,act] at h
  exact ⟨hit,h⟩

include moves in
/-- Only the dimensions and finite complexities of adjacent intersections
enter this growth estimate. The original mask and covering sets may have
arbitrary dimensions. -/
theorem polynomialProgression_of_conjugateIntersections (S : Set (Vec (Alg k) n)) (cover : S ⊆ ⋃ i,C i)
    (P : Poly k n) (ψ : AddChar k ℂ) (d : ℕ)
    (small : ∀ i, (∃ b, complexity (C i ∩ C (σ i)) b) ∧ dimAtMost (C i ∩ C (σ i)) d) :
    PolynomialProgressionBound S P ψ ((residueSize k)^d) := by
  classical
  let e := (Fintype.equivFin I).symm
  let W (a : Fin (Fintype.card I)) := C (e a) ∩ C (σ (e a))
  choose b cb using fun i ↦ (small (e i)).1
  let B := Finset.univ.sup b
  have size := complexity_iUnion_fin W (b:=B) (fun i ↦ (cb i).enlarge (Finset.le_sup (f:=b) (Finset.mem_univ i)))
  have dim := dimAtMost_iUnion_fin W (fun i ↦ (small (e i)).2)
  obtain ⟨D,nn,bound⟩ := polynomialTraceBound_of_geometricGrid _ size dim
  refine ⟨orderOf σ,0,D,orderOf_pos _,nn,?_⟩
  intro v _ L _ _ _ _ j deg
  have hits (x : Vec L n) (hx : extendVec j.toRingHom x ∈ S) : extendVec j.toRingHom x ∈ ⋃ i,W i := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover hx)
    obtain ⟨a,rfl⟩ := e.surjective i
    exact Set.mem_iUnion.mpr ⟨a,extensionPoint_mem_conjugateIntersection C σ moves j v deg _ x hi⟩
  have sizeL : residueSize L = residueSize k ^ (orderOf σ*v+1) := by
    unfold residueSize
    rw [←deg,Module.card_eq_pow_finrank (K:=k) (V:=L),Nat.cast_pow]
  exact (bound L j S P ψ hits).trans_eq (by rw [sizeL,←pow_mul,←pow_mul,Nat.mul_comm])

end DimensionGrowth.EndpointOrthogonality
