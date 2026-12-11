/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneParameterClosure
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearPluckerPlanes
public import DimensionGrowth.Proofs.Algebra.Polynomials.DegreeOneSubspace

/-! The affine part of an actual degree-one parameter surface is a full
plane of normalized Plücker vectors. Its sweep in the original cubic lies
in a proper hyperplane, including when the parameter prime is geometric. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem pivot_slice_of_rank_three {k : Type} [Field k] {n : ℕ} (U : Submodule k (Vec k n))
    (rank : finrank k U = 3) (h : Fin n) (nonzero : ∃ x ∈ U, x h ≠ 0) :
    ∃ p b c : Vec k n, ∀ z : Vec k n, z ∈ U ∧ z h = 1 ↔ ∃ s t : k, z = p + s • b + t • c := by
  obtain ⟨x, hx, nx⟩ := nonzero
  let φ := (LinearMap.proj h : Vec k n →ₗ[k] k).comp U.subtype
  let p : U := (x h)⁻¹ • (⟨x, hx⟩ : U)
  have unit : φ p = 1 := inv_mul_cancel₀ nx
  have onto : Function.Surjective φ := fun y ↦ ⟨y • p, by simp [map_smul, unit]⟩
  have dim := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_self, rank] at dim
  let : Module.Free k (LinearMap.ker φ) := Module.Free.of_divisionRing k (LinearMap.ker φ)
  let b := finBasisOfFinrankEq k (LinearMap.ker φ) (show finrank k (LinearMap.ker φ) = 2 by omega)
  let v (i : Fin 2) : U := (b i).val
  have zero (i : Fin 2) : φ (v i) = 0 := (b i).property
  refine ⟨p.val, (v 0).val, (v 1).val, fun z ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hz, hz'⟩
    let y : U := ⟨z, hz⟩
    let w : LinearMap.ker φ := ⟨y-p, by change φ (y-p) = 0; rw [map_sub, unit, show φ y = 1 from hz', sub_self]⟩
    have expansion := congrArg (fun u : LinearMap.ker φ ↦ (u : U)) (b.sum_equivFun w)
    have eq : b.equivFun w 0 • v 0 + b.equivFun w 1 • v 1 = y-p := by
      simpa only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower] using expansion
    refine ⟨b.equivFun w 0, b.equivFun w 1, ?_⟩
    have solve : y = p + b.equivFun w 0 • v 0 + b.equivFun w 1 • v 1 := by rw [add_assoc, eq]; abel
    exact congrArg Subtype.val solve
  · rintro ⟨s, t, rfl⟩
    refine ⟨(p+s • v 0+t • v 1).property, ?_⟩
    change φ (p+s • v 0+t • v 1) = 1
    simp [map_add, map_smul, unit, zero]

/-- The rank-one directions theorem applied to a degree-one component
of the actual projective chart closure. Its entire pivot-chart sweep
lies in a vector subspace of dimension at most five. -/
theorem degreeOnePlucker_sweep {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (S : Set (Vec k 9)) (P : Ideal (Poly k 216))
    (le : vanishingIdeal k (planePluckerCone e S) ≤ P) (prime : IsProjectiveIdeal P)
    (degree : DimDegree P 2 1) (pivot : X (planePivot e) ∉ P) :
    ∃ H : Submodule k (Vec k 6), finrank k H ≤ 5 ∧ ∀ W : Vec k 9,
      planePluckerVector e W ∈ zeroLocus k P → chartSection e W ⊆ (H : Set _) := by
  obtain ⟨U, rank, locus⟩ := degreeOne_projective_subspace P prime degree
  have nonzero : ∃ x ∈ U, x (planePivot e) ≠ 0 := by
    by_contra! van
    apply pivot
    rw [← (vanishingIdeal_zeroLocus_eq_radical (K := k) P).trans prime.2.1.radical, locus]
    exact fun x hx ↦ (eval_X ..).trans (van x hx)
  obtain ⟨p, b, c, slice⟩ := pivot_slice_of_rank_three U rank _ nonzero
  let index := (finFunctionFinEquiv : (Fin 3 → Fin 6) ≃ Fin 216)
  have coord (W : Vec k 9) (s t : k) (eq : planePluckerVector e W = p + s • b + t • c) :
      ∀ j, planeChartPlucker e W j = (p ∘ index) j + s*(b ∘ index) j + t*(c ∘ index) j := by
    intro j
    simpa only [index, planePluckerVector, Function.comp_apply, Equiv.symm_apply_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun eq (index j)
  obtain ⟨H, dim, inside⟩ := linearPluckerPlane_sweep e (p ∘ index) (b ∘ index) (c ∘ index) (by
    intro s t
    obtain ⟨mem, unit⟩ := (slice _).mpr ⟨s, t, rfl⟩
    obtain ⟨W, eq⟩ := planePlucker_normalized_closure e S (zeroLocus_anti_mono le (locus ▸ mem)) unit
    exact ⟨W, coord W s t eq⟩)
  refine ⟨H, dim, ?_⟩
  intro W onP
  rw [locus] at onP
  obtain ⟨s, t, eq⟩ := (slice _).mp ⟨onP, planePluckerVector_pivot e W⟩
  exact inside W s t (coord W s t eq)

/-- Height contribution in the original fourfold of one degree-one
parameter surface, uniformly over all geometric coefficients. -/
theorem degreeOnePlucker_cubicPoints (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 6), F.IsHomogeneous 3 → Irreducible F →
    ∀ (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (S : Set (Vec (Alg K) 9)) (P : Ideal (Poly (Alg K) 216)),
      vanishingIdeal (Alg K) (planePluckerCone e S) ≤ P → IsProjectiveIdeal P → DimDegree P 2 1 →
      X (planePivot e) ∉ P → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {q : Point K 6 | let x := extendVec (algebraMap K (Alg K)) q.rep
        eval x F = 0 ∧ ∃ W, planePluckerVector e W ∈ zeroLocus (Alg K) P ∧ x ∈ chartSection e W} B) (C*B^4) := by
  obtain ⟨C, pos, count⟩ := properSubspace_cubicPoints K
  refine ⟨C, pos, ?_⟩
  intro F hom irr e S P le prime degree pivot B hB
  obtain ⟨H, rank, sweep⟩ := degreeOnePlucker_sweep e S P le prime degree pivot
  obtain ⟨finite, bound⟩ := count F hom irr H rank B hB
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ finite)).trans bound⟩
  rintro q ⟨⟨onF, W, onP, inside⟩, height⟩
  exact ⟨⟨onF, sweep W onP inside⟩, height⟩

end DimensionGrowth
