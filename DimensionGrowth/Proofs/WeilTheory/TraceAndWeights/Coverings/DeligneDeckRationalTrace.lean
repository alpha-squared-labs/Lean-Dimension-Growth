/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneGroundDeckTwist
import Mathlib.LinearAlgebra.Trace

/-! The arithmetic trace on each translated affine cover is the trace of
the deck element composed with Frobenius on the original rational group. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

theorem trace_of_intertwiningIso {K : Type*} [Field K] {V W : ModuleCat.{v} K}
    (e : V ≅ W) (a : V ⟶ V) (b : W ⟶ W) (eq : a ≫ e.hom = e.hom ≫ b) :
    LinearMap.trace K V a.hom = LinearMap.trace K W b.hom := by
  have h : e.toLinearEquiv.conj a.hom = b.hom := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := e.toLinearEquiv.surjective x
    change e.toLinearEquiv (a.hom (e.toLinearEquiv.symm (e.toLinearEquiv v))) = b.hom (e.toLinearEquiv v)
    rw [LinearEquiv.symm_apply_apply]
    exact ConcreteCategory.congr_hom eq v
  rw [← h,LinearMap.trace_conj']

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
    {R : Type} [CommRing R] [Algebra E R] [Algebra k R] (r s : R)
    (J : CompactificationOf (Over.mk (Spec.algebraMap E R))) (ℓ : ℕ) [Fact ℓ.Prime]
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
local notation "Λ" => ℤ_[ℓ]
local notation "Lin" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (Λ)) ⥤ _) ⋙
  ModuleCat.extendScalars.{0,0,1} (algebraMap (Λ) ℚ_[ℓ])
local notation "F" a:arg b:arg n:arg => (Lin).map (arithmeticDeckTowerFrobenius (k := k) a b J (Alg E) ℓ n p e card)
local notation "deck" t:arg n:arg => (arithmeticDeckRationalAction r s J (Alg E) ℓ n t).asHom

def arithmeticCoverTrace (n : ℤ) : ℚ_[ℓ] := LinearMap.trace ℚ_[ℓ] _ (F r s n).hom

def arithmeticTranslatedTrace (t : PhaseDeck k) (n : ℤ) : ℚ_[ℓ] :=
  LinearMap.trace ℚ_[ℓ] _ ((F r s n) ≫ (deck t n)).hom

variable [Algebra k E] [IsScalarTower k E R]
    (j : E →ₐ[k] Alg k) (t : PhaseDeck k) (D : DeckTwistCoordinates j (phaseDeckCoordinates k t))
local notation "r₁" => r - algebraMap E R D.offset
local notation "s₁" => algebraMap E R D.scale⁻¹ * s

theorem arithmeticCoverTrace_twist (n : ℕ) :
    arithmeticCoverTrace (k := k) (r₁) (s₁) J ℓ p e card n =
      arithmeticTranslatedTrace r s J ℓ p e card t n := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k E (Alg k) := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a ↦ (j.commutes a).symm)
  have : IsAlgClosure E (Alg k) := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Alg k) E⟩
  let σ := IsAlgClosure.equiv E (Alg E) (Alg k)
  exact trace_of_intertwiningIso (arithmeticGroundTwistIso j t D r s (fun _ ↦ rfl) J ℓ σ n) _ _
    (arithmeticGroundTwistIso_frobenius j t D r s (fun _ ↦ rfl) J ℓ σ p e card n)

end DimensionGrowth.Deligne
