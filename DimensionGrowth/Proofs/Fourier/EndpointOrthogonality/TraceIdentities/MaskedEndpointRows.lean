/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Changing coordinates in the finite-field row estimate and the
deleted zero-output locus. Both codimensions are computed in the
original displacement and frequency spaces. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

theorem rows_linearPullback_of_norm_le {k : Type} [Field k] [Fintype k] {m n b : ℕ}
    {F : Vec k n → ℂ} {G : Vec k m → ℂ} {T : List (ℝ × ℕ)} {C : ℝ}
    (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L) (row : rows G T b C)
    (bound : ∀ x, ‖F x‖ ≤ ‖G (L x)‖) : rows F T (n+b) C := by
  let U := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  obtain ⟨S,geometry,estimate⟩ := row
  refine ⟨fun a ↦ U ⁻¹' S a,fun a ha ↦ ⟨complexity_linearPullback U (geometry a ha).1,
    codimAtLeast_surjectivePreimage U (geometricQuotient_surjective L onto) (geometry a ha).2⟩,?_⟩
  intro x
  obtain ⟨a,mem,inside,size⟩ := estimate (L x)
  refine ⟨a,mem,?_,(bound x).trans size⟩
  change U (extendVec (algebraMap k (Alg k)) x)∈S a
  rwa [show U (extendVec (algebraMap k (Alg k)) x)=_ from geometricQuotient_extendVec L x]

/-- In a rational adapted frame, the discarded points are measured by the
same geometric set for every additive character, also for a nonsplit base. -/
theorem normalOutput_deletedLocus {k : Type} [Field k] {n t f j : ℕ}
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t)) (H : NormalForms k t f)
    (M : NormalForms (Alg k) t f) (defn : ∀ i,M.outputs i=geometric (H.outputs i))
    (cod : codimAtLeast {x | M.mapValue x=0} j) :
    ∃ Z : Set (Vec (Alg k) n), complexity Z (n+(t+max f 2+1)) ∧ codimAtLeast Z j ∧
      {x : Vec k n | ¬geomGrid Z x}={x | H.mapValue (e x).2≠0} := by
  let L := (LinearMap.snd k (Vec k f) (Vec k t)).comp e.toLinearMap
  have sur : Function.Surjective L := fun y ↦ ⟨e.symm (0,y),by simp [L]⟩
  let U := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let S := {x | M.mapValue x=0}
  let V : Chart (Alg k) t := ⟨List.ofFn M.outputs,[]⟩
  have size : V.bounded (max f 2) := by
    refine ⟨by simp [V],?_⟩
    simp only [V,List.append_nil,List.forall_mem_ofFn_iff]
    exact fun i ↦ (M.quadratic i).totalDegree_le.trans (le_max_right ..)
  have eq : S=V.carrier := by
    ext x
    simp [S,V,Chart.carrier,NormalForms.mapValue,funext_iff]
  refine ⟨U ⁻¹' S,complexity_linearPullback U (eq ▸ Chart.complexity_carrier size),
    codimAtLeast_surjectivePreimage U (geometricQuotient_surjective L sur) cod,?_⟩
  ext x
  change (¬M.mapValue (U (extendVec (algebraMap k (Alg k)) x))=0) ↔ ¬H.mapValue (e x).2=0
  rw [show U (extendVec (algebraMap k (Alg k)) x)=_ from geometricQuotient_extendVec L x]
  apply not_congr
  have evals (i) : M.mapValue (extendVec (algebraMap k (Alg k)) (L x)) i=
      algebraMap k (Alg k) (H.mapValue (e x).2 i) := by
    rw [NormalForms.mapValue,defn i]
    exact (MvPolynomial.map_eval _ _ _).symm
  simp only [funext_iff,Pi.zero_apply,evals,map_eq_zero]

end DimensionGrowth
