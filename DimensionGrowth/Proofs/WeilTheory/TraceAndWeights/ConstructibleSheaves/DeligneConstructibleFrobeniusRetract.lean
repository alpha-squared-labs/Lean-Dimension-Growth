/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleAffineCharacter
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! A Frobenius-equivariant sign transfer identifies the actual operator
with its restriction to the anti-invariant permutation space. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [NeZero (2 : K)] {V W : ModuleCat.{1} K}
    (i : V ⟶ W) (r : W ⟶ V) (d : W ⟶ W)
    (split : i ≫ r = 𝟙 _ + 𝟙 _) (proj : r ≫ i = 𝟙 _ - d)
local notation "minus" => LinearMap.ker ((LinearMap.id : W →ₗ[K] W) + d.hom)

include split proj in
theorem signInclusion_range : i.hom.range = minus := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    have p := ConcreteCategory.congr_hom proj (i x)
    have q := ConcreteCategory.congr_hom split x
    change i (r (i x)) = i x-d (i x) at p
    change r (i x) = x+x at q
    rw [q,map_add] at p
    change i x + d (i x) = 0
    have eq : i x = -(d (i x)) := add_left_cancel (p.trans (sub_eq_add_neg ..))
    rw [eq_neg_iff_add_eq_zero] at eq
    exact eq
  · intro h
    change w + d w = 0 at h
    have p := ConcreteCategory.congr_hom proj w
    change i (r w) = w-d w at p
    refine ⟨(2 : K)⁻¹ • r w,?_⟩
    have eq : i (r w) = (2:K) • w := calc
      _ = w-d w := p
      _ = (w+w)-(w+d w) := by abel
      _ = _ := by rw [h,sub_zero,two_smul]
    change i.hom ((2:K)⁻¹ • r w) = w
    rw [map_smul,show i.hom (r w) = (2:K) • w from eq,smul_smul,inv_mul_cancel₀ (NeZero.ne _),one_smul]

include split proj in
def signInclusionEquiv : V ≃ₗ[K] minus := by
  have inj : Function.Injective i.hom := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have q := ConcreteCategory.congr_hom split x
    change r (i x) = x+x at q
    change i x = 0 at hx
    rw [hx,map_zero,← two_smul K] at q
    exact (smul_eq_zero.mp q.symm).resolve_left (NeZero.ne _)
  exact (LinearEquiv.ofInjective i.hom inj).trans (LinearEquiv.ofEq _ _ (signInclusion_range i r d split proj))

omit [NeZero (2 : K)] in
theorem signFrobenius_stable (f : W ⟶ W) (comm : f ≫ d = d ≫ f) :
    ∀ x ∈ minus, f.hom x ∈ minus := by
  intro x hx
  have h := ConcreteCategory.congr_hom comm x
  change x + d x = 0 at hx
  change f x + d (f x) = 0
  change d (f x) = f (d x) at h
  rw [h,← map_add,hx,map_zero]

include split proj in
theorem signFrobenius_charpoly (a : V ⟶ V) (b : W ⟶ W) (comm : b ≫ d = d ≫ b)
    (nat : a ≫ i = i ≫ b) [Module.Finite K V] [Module.Finite K W] :
    a.hom.charpoly = (b.hom.restrict (signFrobenius_stable d b comm)).charpoly := by
  let e := signInclusionEquiv i r d split proj
  have eq : e.conj a.hom = b.hom.restrict (signFrobenius_stable d b comm) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    apply Subtype.ext
    change i.hom (a.hom (e.symm (e x))) = b.hom (i.hom x)
    rw [e.symm_apply_apply]
    exact ConcreteCategory.congr_hom nat x
  rw [← eq,LinearEquiv.charpoly_conj]

end DimensionGrowth.Deligne
