/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.BoundaryCharacterExactness
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic

/-! Extending the localization sequence over a field identifies its puncture
coordinates with functions over the new field and transports the actual
pullbacks on its two cohomology groups. -/

@[expose] public noncomputable section
open TensorProduct
open scoped TensorProduct Classical
namespace DimensionGrowth
set_option quotPrecheck false

variable {R F I k V W : Type*} [Field R] [Field F] [Algebra R F]
  [Fintype I] [DecidableEq I] [AddCommGroup k]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (δ : (I → R) →ₗ[R] V) (toOrd : V →ₗ[R] W)
  (boundaryKer : ∀ h, δ h = 0 ↔ ∃ c, ∀ i, h i = c)
  (seq : Function.Exact δ toOrd)
  (u : k → I → I) (op : k → Module.End R V) (ow : k → Module.End R W)
  (bdDeck : ∀ a h, op a (δ h) = δ (h ∘ u a))
  (ordDeck : ∀ a x, toOrd (op a x) = ow a (toOrd x))

local notation "coords" => TensorProduct.piScalarRight R F F I
local notation "δF" => (δ.baseChange F).comp (coords).symm.toLinearMap

include boundaryKer in
private theorem boundaryScalarExtension_ker (h : I → F) :
    δF h = 0 ↔ ∃ c, ∀ i, h i = c := by
  let diag : R →ₗ[R] (I → R) := LinearMap.pi (fun _ ↦ LinearMap.id)
  have ex : Function.Exact diag δ := fun x ↦ (boundaryKer x).trans
    ⟨fun ⟨c,hc⟩ ↦ ⟨c,funext (fun i ↦ (hc i).symm)⟩,
     fun ⟨c,hc⟩ ↦ ⟨c,fun i ↦ (congrFun hc i).symm⟩⟩
  have extEx : Function.Exact (diag.baseChange F) (δ.baseChange F) := Module.Flat.lTensor_exact F ex
  change δ.baseChange F ((coords).symm h) = 0 ↔ _
  rw [extEx]
  constructor
  · rintro ⟨x,hx⟩
    rw [← (coords).apply_symm_apply h,← hx]
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul c a => exact ⟨a • c,fun _ ↦ rfl⟩
    | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,fun i ↦ by simp only [map_add,Pi.add_apply,ha i,hb i]⟩
  · rintro ⟨c,hc⟩
    refine ⟨c ⊗ₜ[R] 1,(coords).injective ?_⟩
    rw [(coords).apply_symm_apply]
    funext i
    exact (one_smul R c).trans (hc i).symm

include seq in
private theorem boundaryScalarExtension_exact : Function.Exact δF (toOrd.baseChange F) := by
  have h : Function.Exact (δ.baseChange F) (toOrd.baseChange F) := Module.Flat.lTensor_exact F seq
  intro x
  rw [h]
  exact ⟨fun ⟨v,hv⟩ ↦ ⟨coords v,by simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] using hv⟩,fun ⟨v,hv⟩ ↦ ⟨(coords).symm v,hv⟩⟩

omit [AddCommGroup k] in
include bdDeck in
private theorem boundaryScalarExtension_pullback (a : k) (h : I → F) :
    (op a).baseChange F (δF h) = δF (h ∘ u a) := by
  let pull := LinearMap.funLeft R R (u a)
  have square : (op a).comp δ = δ.comp pull := LinearMap.ext (bdDeck a)
  have squareF := congrArg (LinearMap.baseChange F) square
  simp only [LinearMap.baseChange_comp] at squareF
  have perm (z : F ⊗[R] (I → R)) : coords (pull.baseChange F z) = coords z ∘ u a := by
    induction z using TensorProduct.inductionOn with
    | tmul c v => rfl
    | add x y hx hy => funext i; simp only [map_add,Pi.add_apply,Function.comp_apply,congrFun hx i, congrFun hy i]
  have p := perm ((coords).symm h)
  rw [(coords).apply_symm_apply] at p
  change ((op a).baseChange F ∘ₗ δ.baseChange F) _ = _
  rw [squareF]
  exact congrArg (δ.baseChange F) ((coords).injective (p.trans ((coords).apply_symm_apply _).symm))

include boundaryKer seq bdDeck ordDeck in
/-- Over the new coefficient field, a nontrivial character of the compact
group contributes at most the sum of its puncture and complete-curve ranks. -/
theorem compactCharacter_baseChange_finrank_le (χ : AddChar k F) (non : χ ≠ 1)
    (o : I) (fixed : ∀ a, u a o = o)
    [Module.Finite F (pullbackCharacterSpace χ (fun a ↦ LinearMap.funLeft F F (u a)))]
    [Module.Finite F (pullbackCharacterSpace χ (fun a ↦ (ow a).baseChange F))] :
    Module.finrank F (pullbackCharacterSpace χ (fun a ↦ (op a).baseChange F)) ≤
      Module.finrank F (pullbackCharacterSpace χ (fun a ↦ LinearMap.funLeft F F (u a))) +
        Module.finrank F (pullbackCharacterSpace χ (fun a ↦ (ow a).baseChange F)) := by
  apply compactCharacter_finrank_le_boundary_add_ordinary χ o u fixed _ _ δF (toOrd.baseChange F)
    (boundaryScalarExtension_ker δ boundaryKer) (boundaryScalarExtension_exact δ toOrd seq)
    (boundaryScalarExtension_pullback δ u op bdDeck) _ non
  intro a x
  have eq : toOrd.comp (op a) = (ow a).comp toOrd := LinearMap.ext (ordDeck a)
  have eqF := congrArg (LinearMap.baseChange F) eq
  simp only [LinearMap.baseChange_comp] at eqF
  exact LinearMap.congr_fun eqF x

end DimensionGrowth
