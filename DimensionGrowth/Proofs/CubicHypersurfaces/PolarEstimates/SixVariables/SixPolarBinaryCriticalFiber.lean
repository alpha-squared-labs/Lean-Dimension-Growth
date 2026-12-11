/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeLine
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeCritical

/-! When the joined differential has a one-dimensional kernel, its
masked ternary fibre is an explicitly parametrized affine line. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] (M : SixPolarBinaryModel k)

theorem criticalMap_radial (p : Vec k 3) (h : Vec k 2) (zero : M.factor p=0) :
    M.criticalMap p h p=(2:k) • (M.ternary.mapValue p,M.linearTerm p) := by
  have radial {f : ℕ} (Q : Fin f → Poly k 3) (hom : ∀ i,(Q i).IsHomogeneous 2) :
      (jacobian Q p).mulVecLin p=(2:k) • (fun i ↦ eval p (Q i)) := by
    have sum := quadric_shift Q hom p p
    rw [←two_smul k p] at sum
    funext i
    have t := congrFun sum i
    simp only [Pi.add_apply,(hom i).eval_smul,Pi.smul_apply,smul_eq_mul] at t ⊢
    linear_combination -t
  refine Prod.ext (radial _ M.ternary.quadratic) ?_
  change (jacobian M.mixed p).mulVecLin p+M.factor p • _=_
  rw [zero,zero_smul,add_zero]
  exact radial _ M.homogeneous

/-- One centre serves every scalar through the radial correction -p/2. -/
theorem criticalFiber_image (p t u : Vec k 3) (v : Vec k 5) (h w : Vec k 2) (b : k) (nb : b≠0)
    (zero : M.factor p=0) (ker : (M.criticalMap p h).ker=k ∙ u) (sol : M.criticalMap p h t=(v,w)) :
    let a := b⁻¹ • t+ -((2:k)⁻¹ • p)
    M.criticalFiber p v h w b=(M.lineMask a p u).image (fun s ↦ a+s • u) := by
  classical
  intro a
  let C := M.criticalMap p h
  have base : b • (C a+(M.ternary.mapValue p,M.linearTerm p))=(v,w) := by
    dsimp only [a,C]
    rw [map_add,map_neg,map_smul,map_smul,M.criticalMap_radial p h zero,inv_smul_smul₀ (NeZero.ne (2:k))]
    simp [smul_inv_smul₀ nb,sol]
  have nul : C u=0 := by
    apply LinearMap.mem_ker.mp
    rw [show C.ker=k ∙ u from ker]
    exact Submodule.mem_span_singleton_self u
  ext x
  rw [M.criticalFiber_iff p v h w x b zero,Finset.mem_image]
  constructor
  · rintro ⟨left,right,eq⟩
    have same : C x=C a := add_right_cancel (smul_right_injective _ nb (eq.trans base.symm))
    have sub : x-a∈k ∙ u := by
      rw [←ker,LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact same
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp sub
    have rep : a+s • u=x := by rw [hs]; abel
    exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [rep]; exact ⟨left,right⟩⟩,rep⟩
  rintro ⟨s,mem,rfl⟩
  have mask := (Finset.mem_filter.mp mem).2
  refine ⟨mask.1,mask.2,?_⟩
  change b • (C (a+s • u)+_)=(v,w)
  rwa [map_add,map_smul,nul,smul_zero,add_zero]

end DimensionGrowth.SixPolarBinaryModel
