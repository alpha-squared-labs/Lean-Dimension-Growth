/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FibreLayers
import Mathlib.Tactic

/-! A nonzero last partial makes every relevant fibre thin. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SharpHeavy

theorem thin {K : Type} [Field K] [NumberField K] {m h : ℕ} (σ : Equiv.Perm (Fin (m+h)))
    {G : Poly K (m+h)} {w : Vec ℝ (m+h)} {S : Set (Vec K 9)}
    {L : Vec K 9 →ₗ[K] Vec K (m+h)} (Z : Vec K 9 →ₗ[K] Vec K m)
    (sur : Function.Surjective L) (base : ∀ x (i : Fin m), Z x i = L x (σ (i.castAdd h)))
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w)
    (heavy : ∀ i : Fin h, 1/2 < w (σ (Fin.natAdd m i)))
    (zeros : ∀ x ∈ S, eval (L x) G = 0)
    (regular : ∀ x ∈ S, ∃ i : Fin h, eval (L x) (pderiv (σ (Fin.natAdd m i)) G) ≠ 0) :
    SharpNear.thin Z.ker (8-m) S := by
  have onto : Function.Surjective Z := by
    intro v
    obtain ⟨x,hx⟩ := sur ((Fin.append v (0 : Vec K h)) ∘ σ.symm)
    exact ⟨x,funext fun i ↦ by simp [base,hx]⟩
  have rank := Z.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  intro a ha
  let top (i : Fin h) := σ (Fin.natAdd m i)
  have inj : Function.Injective top := σ.injective.comp (Fin.natAdd_injective h m)
  let T : Vec K 9 →ₗ[K] Vec K h := LinearMap.pi fun i ↦ (LinearMap.proj (top i)).comp L
  let f := ((aeval (R:=K) (L a)).toLinearMap.comp (fibrePolarMap G top)).comp T
  have strict : Z.ker ⊓ f.ker < Z.ker := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro e
    obtain ⟨i,hi⟩ := regular a ha
    obtain ⟨x,hx⟩ := sur ((Fin.append (0 : Vec K m) (Pi.single i (1:K))) ∘ σ.symm)
    have ker : Z x = 0 := by ext j; simp [base,hx]
    have one : T x = Pi.single i 1 := by ext j; simp [T,top,hx]
    have z : f x = 0 := (show x ∈ Z.ker ⊓ f.ker by rw [e]; exact ker).2
    apply hi
    simpa [f,one,fibrePolarMap,Fintype.linearCombination_apply_single,aeval_eq_eval,top] using z
  refine ⟨Z.ker ⊓ f.ker,by have := Submodule.finrank_lt_finrank_of_lt strict; omega,?_⟩
  intro x hx dir
  refine ⟨dir,?_⟩
  have same : Z x = Z a := sub_eq_zero.mp ((Z.map_sub ..).symm.trans dir)
  have id := heavyFibre_eval_sub hom weights top inj heavy (z:=L x) (y:=L a) (by
    intro i notTop
    obtain ⟨j,rfl⟩ := (sortedBlocks_cover (m:=m) (h:=h) σ i).resolve_right notTop
    exact (base x j).symm.trans ((congrFun same _).trans (base a j)))
  have diff : T (x-a) = (L x-L a) ∘ top := funext fun i ↦ congrFun (L.map_sub ..) _
  change aeval (L a) (fibrePolarMap G top (T (x-a))) = 0
  rw [aeval_eq_eval,diff,←id,zeros x hx,zeros a ha,sub_zero]

end DimensionGrowth.SharpHeavy
