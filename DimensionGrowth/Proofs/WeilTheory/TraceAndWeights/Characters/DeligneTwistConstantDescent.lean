/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneTwistSchemeFrobenius
import Mathlib.RingTheory.TensorProduct.Maps

/-! The change from a translated cover to its geometric model also
intertwines inverse arithmetic descent on the constants. Unlike relative
Frobenius, this is an automorphism on the unreduced coordinate ring. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open DeckPair EtaleSiteComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

section Constants
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Type) [CommRing A] [Algebra E A]
    (σ : Ω ≃ₐ[E] Ω)

def constantDescentEnd : Ω ⊗[E] A →ₐ[E] Ω ⊗[E] A :=
  Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id E A)

theorem constantDescentEnd_left (t : Ω) :
    constantDescentEnd A σ (algebraMap Ω (Ω ⊗[E] A) t) = algebraMap Ω (Ω ⊗[E] A) (σ t) := by
  change (σ t) ⊗ₜ[E] (AlgHom.id E A) 1 = _
  rfl

theorem constantDescentEnd_right (t : A) :
    constantDescentEnd A σ (Algebra.TensorProduct.includeRight t) =
      (Algebra.TensorProduct.includeRight : A →ₐ[E] Ω ⊗[E] A) t := by
  change (σ 1) ⊗ₜ[E] t = (1 : Ω) ⊗ₜ[E] t
  rw [map_one]

theorem affineConstantDescent_eq :
    baseChangedConstantMap (affineGeometricSquare E Ω A) σ =
      Spec.map (CommRingCat.ofHom (constantDescentEnd A σ).toRingHom) := by
  apply (affineGeometricSquare E Ω A).hom_ext
  · rw [baseChangedConstantMap,IsPullback.lift_fst,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun z ↦ (constantDescentEnd_right A σ z).symm)))
  · rw [baseChangedConstantMap,IsPullback.lift_snd]
    unfold Spec.algebraMap
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun z ↦ (constantDescentEnd_left A σ z).symm)))
end Constants

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
  (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
  {R : Type} [CommRing R] [Algebra E R] (r s : R)
  [Algebra E (Alg k)] (hj : ∀ u : E, algebraMap E (Alg k) u = j u)

def chartFieldFrobenius (j : E →ₐ[k] Alg k) (hj : ∀ u : E, algebraMap E (Alg k) u = j u) : Alg k ≃ₐ[E] Alg k :=
  AlgEquiv.ofCommutes (phaseFieldFrobenius j).toRingEquiv (fun z ↦ by
    change phaseFieldFrobenius j (algebraMap E (Alg k) z) = _
    rw [hj]
    exact (phaseFieldFrobenius_fixed_iff j _).mpr ⟨z,rfl⟩)

local notation "Ω" => Alg k
local notation "U" => deckPairRing k r s
local notation "r₁" => r - algebraMap E R D.offset
local notation "s₁" => algebraMap E R D.scale⁻¹*s
local notation "W" => deckPairRing k r₁ s₁
local notation "S₀" => constantDescentEnd (U) (chartFieldFrobenius j hj).symm
local notation "S₁" => constantDescentEnd (W) (chartFieldFrobenius j hj).symm
local notation "c" => arithmeticTwistComparison j g D r s hj
local notation "d" => inverseDeckTranslation (E := E) g r s
local notation "δ" => algebraMap k Ω g.1
local notation "ε" => if g.2 then (-1 : Ω) else 1
local notation "a" => D.additive
local notation "b" => D.square
local notation "x₀" => x (k := k) (E := E) Ω r s
local notation "x₁" => x (k := k) (E := E) Ω r₁ s₁
local notation "y₀" => y (k := k) (E := E) Ω r s
local notation "y₁" => y (k := k) (E := E) Ω r₁ s₁
local notation "h" => algebraMap Ω (Ω ⊗[E] W)

theorem arithmeticTwistComparison_inverseDescent :
    (S₁).comp ((c).toAlgHom.restrictScalars E) =
      ((c).toAlgHom.restrictScalars E).comp (((d).restrictScalars E).comp (S₀)) := by
  let σ := chartFieldFrobenius j hj
  have ha : σ.symm (a) = a - δ := by
    apply σ.injective
    rw [AlgEquiv.apply_symm_apply,map_sub]
    change _ = phaseFieldFrobenius j (a) - phaseFieldFrobenius j (δ)
    rw [D.additiveMove,AlgEquiv.commutes,add_sub_cancel_right]
  have hb : σ.symm (b) = ε * b := by
    apply σ.injective
    rw [AlgEquiv.apply_symm_apply,map_mul]
    have se : σ (ε) = ε := by split <;> simp
    rw [se,show σ (b) = ε * b from D.squareMove,← mul_assoc]
    split <;> simp
  have cx : (c) (x₀) = (x₁) + (h) (a) := by simp only [arithmeticTwistComparison,translateEquiv_apply,translate_x]
  have cy : (c) (y₀) = (h) (b) * (y₁) := by simp only [arithmeticTwistComparison,translateEquiv_apply,translate_y,Units.val_mk0]
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro z
    change (S₁) ((c) (algebraMap Ω _ z)) = (c) ((d) ((S₀) (algebraMap Ω _ z)))
    rw [AlgEquiv.commutes,constantDescentEnd_left,constantDescentEnd_left,AlgHom.commutes,AlgEquiv.commutes]
  · apply AdjoinRoot.algHom_ext' (AdjoinRoot.algHom_ext' (AlgHom.ext ?_) ?_) ?_
    · intro z
      let t := chart (k := k) (E := E) Ω r s z
      let t' := chart (k := k) (E := E) Ω r₁ s₁ z
      have co : (c) t = t' := by simp only [t,t',arithmeticTwistComparison,translateEquiv_apply,translate_chart]
      change (S₁) ((c) t) = (c) ((d) ((S₀) t))
      rw [co,show (S₁) t' = t' from constantDescentEnd_right ..,show (S₀) t = t from constantDescentEnd_right ..]
      simpa only [t,inverseDeckTranslation,translate_chart] using co.symm
    · change (S₁) ((c) (x₀)) = (c) ((d) ((S₀) (x₀)))
      rw [cx,map_add,constantDescentEnd_left,show (S₁) (x₁) = x₁ from constantDescentEnd_right ..,
        show (S₀) (x₀) = x₀ from constantDescentEnd_right ..]
      simp only [inverseDeckTranslation,translate_x,map_add,AlgEquiv.commutes,cx,ha,map_sub,map_neg,σ]
      abel
    · change (S₁) ((c) (y₀)) = (c) ((d) ((S₀) (y₀)))
      rw [cy,map_mul (S₁) ((h) (b)) (y₁),constantDescentEnd_left,show (S₁) (y₁) = y₁ from constantDescentEnd_right ..,
        show (S₀) (y₀) = y₀ from constantDescentEnd_right ..]
      change (h) (σ.symm (b)) * _ = _
      simp only [hb,inverseDeckTranslation,translate_y,map_mul,AlgEquiv.commutes,cy,mul_assoc]

theorem arithmeticTwist_inverseConstantMap :
    baseChangedConstantMap (affineGeometricSquare E Ω (W)) (chartFieldFrobenius j hj).symm ≫
      Spec.map (CommRingCat.ofHom (c).toRingHom) =
    Spec.map (CommRingCat.ofHom (c).toRingHom) ≫ Spec.map (CommRingCat.ofHom (d).toRingHom) ≫
      baseChangedConstantMap (affineGeometricSquare E Ω (U)) (chartFieldFrobenius j hj).symm := by
  rw [affineConstantDescent_eq,affineConstantDescent_eq,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (arithmeticTwistComparison_inverseDescent j g D r s hj)

end DimensionGrowth.Deligne
