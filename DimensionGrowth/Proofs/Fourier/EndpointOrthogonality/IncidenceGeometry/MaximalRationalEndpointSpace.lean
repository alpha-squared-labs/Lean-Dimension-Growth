/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointRationalDirections
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Projection

/-! The full portion of the geometric free space visible over the
original residue field. A complement and bases exist over that field;
the resulting orthogonality removes exactly this many coordinates. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n f t : ℕ}

def maximalRationalEndpointSpace (E : Endpoint k n f t) : Submodule k (Vec k n) :=
  let embed : Vec k n →ₗ[k] Vec (Alg k) n := LinearMap.pi fun i ↦
    (Algebra.linearMap k (Alg k)).comp (LinearMap.proj i)
  let normal := (LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) t)).comp E.frame.toLinearMap
  LinearMap.ker ((normal.restrictScalars k).comp embed)

theorem mem_maximalRationalEndpointSpace (E : Endpoint k n f t) (x : Vec k n) :
    x ∈ maximalRationalEndpointSpace E ↔ (E.frame (extendVec (algebraMap k (Alg k)) x)).2 = 0 := Iff.rfl

/-- Independent rational vectors remain independent over the algebraic
closure, so the rational free space has dimension at most f. -/
theorem maximalRationalEndpointSpace_finrank (E : Endpoint k n f t) :
    finrank k (maximalRationalEndpointSpace E) ≤ f := by
  let U := maximalRationalEndpointSpace E
  let B := Module.finBasis k U
  let q (i : Fin (finrank k U)) := extendVec (algebraMap k (Alg k)) (B i : Vec k n)
  let u (i) := (E.frame (q i)).1
  have base := B.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have independent : LinearIndependent (Alg k) q :=
    (linearIndependent_algebraMap_comp_iff (S := Alg k) (v := fun i ↦ (B i : Vec k n))).2 base
  have on (i) : E.frame (q i) = (u i,0) :=
    Prod.ext rfl ((mem_maximalRationalEndpointSpace E _).1 (B i).property)
  have independentFree : LinearIndependent (Alg k) u := by
    apply LinearIndependent.of_comp (LinearMap.inl (Alg k) (Vec (Alg k) f) (Vec (Alg k) t))
    have pair := independent.map' E.frame.toLinearMap E.frame.ker
    simpa only [Function.comp_def,LinearEquiv.coe_toLinearMap,on,LinearMap.inl_apply] using pair
  simpa using independentFree.fintype_card_le_finrank

/-- One may always choose a ground-field frame realizing the whole
rational free space. Every other ground-field frame in the geometric
free directions has at most that many free coordinates. -/
theorem maximalRationalEndpointFrame (E : Endpoint k n f t) :
    let U := maximalRationalEndpointSpace E
    ∃ (m : ℕ) (e : Vec k n ≃ₗ[k] (Vec k (finrank k U) × Vec k m)),
      rationalEndpointDirections E e ∧ (∀ z, (e z).2 = 0 ↔ z ∈ U) ∧
      ∀ {s v : ℕ} (e' : Vec k n ≃ₗ[k] (Vec k s × Vec k v)),
        rationalEndpointDirections E e' → s ≤ finrank k U := by
  intro U
  obtain ⟨W,comp⟩ := U.exists_isCompl
  let split := U.prodEquivOfIsCompl W comp
  let u := (Module.finBasis k U).equivFun
  let w := (Module.finBasis k W).equivFun
  let e := split.symm.trans (u.prodCongr w)
  have which (z : Vec k n) : (e z).2 = 0 ↔ z ∈ U := by
    change w (split.symm z).2 = 0 ↔ z ∈ U
    rw [LinearEquiv.map_eq_zero_iff]
    exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero U W comp
  refine ⟨finrank k W,e,fun y ↦ (mem_maximalRationalEndpointSpace E _).1 ((which _).1 ?_),which,?_⟩
  · rw [e.apply_symm_apply]
  · intro s v e' dirs
    let J := e'.symm.toLinearMap.comp (LinearMap.inl k (Vec k s) (Vec k v))
    let L := J.codRestrict U (fun z ↦ (mem_maximalRationalEndpointSpace E _).2 (dirs z))
    have inj : Function.Injective L := by
      intro x y eq
      exact congrArg Prod.fst (e'.symm.injective (congrArg Subtype.val eq))
    simpa using LinearMap.finrank_le_finrank_of_injective (f := L) inj

end DimensionGrowth
