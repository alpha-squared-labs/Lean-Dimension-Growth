/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineEndpointPhase
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The exceptional zero polynomial fixes two independent normal
frequency coordinates. The simultaneous vanishing of the two plane
frequencies and the extra-point frequency fixes three more. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- For fixed nonzero ratio distinct from one, the identically zero
phase fixes the restriction of the output covector to the image of
the mixed map. Every binary covector can occur as such a restriction. -/
theorem baseLineEndpointPhase_zeroConstraints (G : Poly k 4) (p : Vec k 4)
    (Γ : Vec k 2 →ₗ[k] Vec k 6) (inj : Function.Injective Γ) (ρ : k) (nρ : ρ≠0) (n₁ : ρ≠1) :
    ∃ (L : Vec k 6 →ₗ[k] Vec k 2) (d : Vec k 2),Function.Surjective L ∧
      ∀ c,baseLineEndpointPhase G p Γ c=0 → L c=d := by
  let D := dotProductEquiv k (Fin 6)
  let B := dotProductEquiv k (Fin 2)
  let L := B.symm.toLinearMap.comp (Γ.dualMap.comp D.toLinearMap)
  have onto : Function.Surjective L := B.symm.surjective.comp
    ((LinearMap.dualMap_surjective_of_injective inj).comp D.surjective)
  by_cases any : ∃ c,baseLineEndpointPhase G p Γ c=0
  swap
  · exact ⟨L,0,onto,fun c hc ↦ (any ⟨c,hc⟩).elim⟩
  obtain ⟨b,van⟩ := any
  refine ⟨L,L b,onto,fun c hc ↦ congrArg B.symm ?_⟩
  apply LinearMap.ext
  intro z
  let x := (![z 0,z 1,ρ] : Vec k 3)
  have plane : baseLinePhasePlane k x=z := by funext i;fin_cases i <;> rfl
  have scalar : x 2=ρ := rfl
  have eq := (baseLineEndpointPhase_eval G p Γ c x).symm.trans
    (((congrArg (eval x) (hc.trans van.symm))).trans (baseLineEndpointPhase_eval G p Γ b x))
  rw [plane,scalar] at eq
  exact mul_left_cancel₀ (mul_ne_zero nρ (sub_ne_zero.mpr n₁.symm)) (add_left_cancel eq)

/-- Geometric codimension two of the exceptional output covectors. -/
theorem baseLineEndpointPhase_zeroDimension [Infinite k] (G : Poly k 4) (p : Vec k 4)
    (Γ : Vec k 2 →ₗ[k] Vec k 6) (inj : Function.Injective Γ) :
    dimAtMost {c | baseLineEndpointPhase G p Γ c=0} 4 := by
  obtain ⟨ρ,hρ⟩ := Infinite.exists_notMem_finset ({0,1} : Finset k)
  have nρ : ρ≠0 := fun eq ↦ hρ (by simp [eq])
  have n₁ : ρ≠1 := fun eq ↦ hρ (by simp [eq])
  obtain ⟨L,d,onto,fix⟩ := baseLineEndpointPhase_zeroConstraints G p Γ inj ρ nρ n₁
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have four : finrank k L.ker=4 := by omega
  apply dimAtMost_subset (T:={c | L c=d}) (d:=4) (fun _ h ↦ fix _ h)
  simpa only [four] using affineLinearFibre_dimension L d

/-- The three linear exceptional conditions on the tangent covector are
independent exactly because the extra point lies outside the base plane. -/
theorem baseLineEndpointPhase_frequencyRank (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0) :
    ∃ L : Vec k 4 →ₗ[k] Vec k 3, Function.Surjective L ∧
      ∀ l,L l=![l 2,l 3,dot l p] := by
  let h (i : Fin 3) : Module.Dual k (Vec k 4) :=
    ![LinearMap.proj 2,LinearMap.proj 3,(dotProductEquiv k (Fin 4)) p] i
  let L := LinearMap.pi h
  have val (l : Vec k 4) : L l=![l 2,l 3,dot l p] := by
    funext i; fin_cases i
    · rfl
    · rfl
    · exact dotProduct_comm p l
  refine ⟨L,fun y ↦ ?_,val⟩
  let b := y 2-y 0*p 2-y 1*p 3
  rcases off with nz | nz
  · refine ⟨![b/p 0,0,y 0,y 1],?_⟩
    rw [val]; funext i;fin_cases i
    · rfl
    · rfl
    · change dot ![b/p 0,0,y 0,y 1] p=y 2
      simp [dot,Fin.sum_univ_succ,nz,b]
  · refine ⟨![0,b/p 1,y 0,y 1],?_⟩
    rw [val]; funext i;fin_cases i
    · rfl
    · rfl
    · change dot ![0,b/p 1,y 0,y 1] p=y 2
      simp [dot,Fin.sum_univ_succ,nz,b]

theorem baseLineEndpointPhase_frequencyDimension [Infinite k] (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0) :
    dimAtMost {l : Vec k 4 | l 2=0 ∧ l 3=0 ∧ dot l p=0} 1 := by
  obtain ⟨L,onto,val⟩ := baseLineEndpointPhase_frequencyRank p off
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have one : finrank k L.ker=1 := by omega
  apply dimAtMost_subset _ (one ▸ affineLinearFibre_dimension L 0)
  intro l h
  rw [Set.mem_ofPred_eq,val]
  obtain ⟨h₂,h₃,hp⟩ := h
  funext i;fin_cases i <;> assumption

end DimensionGrowth
