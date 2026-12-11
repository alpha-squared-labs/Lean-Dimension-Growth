/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionPlanePoints
public import DimensionGrowth.Proofs.Algebra.Polynomials.DegreeOneSubspace
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ParameterSurfaceHeights

/-! The nonlinear components of a proper three-space section in the
original projective embedding. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def sectionOffLinearComponents (K : Type) [Field K] {n : ℕ} (F : Poly (Alg K) n)
    (U : Submodule (Alg K) (Vec (Alg K) n)) (u : ℕ) : Set (Point K n) :=
  {q | let x := extendVec (algebraMap K (Alg K)) q.rep
    x ∈ U ∧ eval x F = 0 ∧ ∀ W ∈ sectionLinearComponents F U u, x ∉ W}

def sectionOffPlanes (K : Type) [Field K] {n : ℕ} (F : Poly (Alg K) n)
    (U : Submodule (Alg K) (Vec (Alg K) n)) : Set (Point K n) :=
  sectionOffLinearComponents K F U 2

/-- A proper cubic cut in the original embedding, away from its linear
components. The heights of the section and of its components may vary. -/
theorem sectionOffLinearComponents_height_count (K : Type) [Field K] [NumberField K] {N : ℕ} (u : ℕ)
    (ε : ℝ) (hε : 0 < ε) (estimates : ∀ δ, 2 ≤ δ → δ ≤ 3 → varietyEstimate K N δ (· = u) ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) (N+1)) (U : Submodule (Alg K) (Vec (Alg K) (N+1))),
      F.IsHomogeneous 3 → finrank (Alg K) U = u+2 → (∃ z ∈ U, eval z F ≠ 0) → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (sectionOffLinearComponents K F U u) B) (C*B^((u:ℝ)+ε)) := by
  classical
  by_cases hN : u ≤ N+1
  case neg =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro F U hom rank
    have ambient := (Submodule.finrank_le U).trans_eq (finrank_fin_fun (Alg K))
    omega
  obtain ⟨c, hc, estimate⟩ := geometricComponents_height_count K N 3 u hN ε hε estimates
  refine ⟨3*c, by positivity, ?_⟩
  intro F U hom rank proper B hB
  let k := Alg K
  let I := vanishingIdeal k (U : Set (Vec k (N+1)))
  have cut : F ∉ I := by
    obtain ⟨x, hx, ne⟩ := proper
    exact fun mem ↦ ne (mem x hx)
  obtain ⟨l, total, props, covers⟩ := properSection_components (d := u+1) I
    (subspaceIdeal_dimension U rank).1 (subspaceIdeal_degreeOne U rank) hom cut (by decide)
  have budget : (l.map (fun t ↦ t.2.2)).sum ≤ 3 := by simpa using total
  have len : l.length ≤ 3 := by
    have bound := (l.map (fun t ↦ t.2.2)).length_nsmul_le_sum 1 (by
      intro a ha; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      exact (props t ht).2.2.2.1)
    exact (by simpa using bound : l.length ≤ (l.map (fun t ↦ t.2.2)).sum).trans budget
  let T := {i : Fin l.length // 2 ≤ (l.get i).2.2}
  have num : Fintype.card T ≤ 3 := (Fintype.card_subtype_le _).trans (by simpa using len)
  let pts (i : T) := atHeight (geometricIdealPoints K (l.get i.val).1) B
  have each (i : T) : CardBound (pts i) (c*B^((u:ℝ)+ε)) := by
    have mem := l.get_mem i.val
    obtain ⟨_, prime, dim, pos, degree⟩ := props _ mem
    have small : (l.get i.val).2.2 ≤ 3 :=
      (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem (f := fun t ↦ t.2.2) mem)).trans budget
    exact estimate _ _ _ prime degree pos small (by omega) (fun _ ↦ i.property) B hB
  refine (cardBound_of_finite_cover _ pts ?_ each).weaken ?_
  · rintro q ⟨⟨inU, van, noPlane⟩, height⟩
    let ι := algebraMap K k
    let x := extendVec ι q.rep
    have nz : x ≠ 0 := fun eq ↦ q.rep_ne_zero (funext fun j ↦ ι.injective ((congrFun eq j).trans (map_zero ι).symm))
    have inI : x ∈ zeroLocus k I := (subspace_zeroLocus U).ge inU
    obtain ⟨t, ht, mem⟩ := (covers x nz).mp ((mem_zeroLocus_principalSection I F x).mpr ⟨inI, van⟩)
    obtain ⟨minimal, prime, dim, pos, degree⟩ := props t ht
    have nonlinear : 2 ≤ t.2.2 := by
      by_contra! small
      have one : t.2.2 = 1 := by omega
      obtain ⟨W, dimW, eq⟩ := degreeOne_projective_subspace t.1 prime (one ▸ degree)
      have geometric (y : Vec k (N+1)) (hy : y ∈ W) : y ∈ U ∧ eval y F = 0 := by
        have point := (mem_zeroLocus_principalSection I F y).mp (zeroLocus_anti_mono (K := k) minimal.le (eq.ge hy))
        exact ⟨(subspace_zeroLocus U).le point.1, point.2⟩
      exact noPlane W ⟨dimW.trans dim, fun _ h ↦ (geometric _ h).1, fun _ h ↦ (geometric _ h).2⟩ (eq.le mem)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨⟨i, nonlinear⟩, mem, height⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast num) (by positivity)

theorem sectionOffPlanes_height_count (K : Type) [Field K] [NumberField K] {N : ℕ} (ε : ℝ) (hε : 0 < ε)
    (surfaces : ∀ δ, 2 ≤ δ → δ ≤ 3 → varietyEstimate K N δ (· = 2) ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) (N+1)) (U : Submodule (Alg K) (Vec (Alg K) (N+1))),
      F.IsHomogeneous 3 → finrank (Alg K) U = 4 → (∃ z ∈ U, eval z F ≠ 0) → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (sectionOffPlanes K F U) B) (C*B^(2+ε)) := by
  simpa only [sectionOffPlanes,Nat.cast_ofNat] using sectionOffLinearComponents_height_count K 2 ε hε surfaces

end DimensionGrowth
