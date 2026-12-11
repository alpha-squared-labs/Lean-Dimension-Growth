/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineGermFibreSquare
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyProjectionBounds

/-! A total-space affine chart on the original trait has an open geometric
generic chart of the same dimension as its ordinary generic fibre. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (D K Ω R : Type) [CommRing D] [Field K] [Field Ω] [CommRing R]
  [Algebra D K] [Algebra K Ω] [Algebra D Ω] [IsScalarTower D K Ω] [Algebra D R]

/-- Ordinary and geometric generic charts have equal dimension under
algebraic extension of the generic ground field. -/
theorem affineChart_algebraicExtension_dimension [Algebra.IsAlgebraic K Ω] :
    ringKrullDim (Ω ⊗[D] R) = ringKrullDim (K ⊗[D] R) := by
  let A := K ⊗[D] R
  let e := (Algebra.TensorProduct.comm K A Ω).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange D K K Ω R).toRingEquiv
  have : FaithfulSMul A (A ⊗[K] Ω) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Algebra.TensorProduct.includeLeft_injective (S := K) (A := A) (algebraMap K Ω).injective)
  have : Algebra.IsIntegral K Ω := Algebra.IsAlgebraic.isIntegral
  exact (ringKrullDim_eq_of_ringEquiv e).symm.trans (dimension_eq_of_integral_extension (R := A) (A := A ⊗[K] Ω))

local notation "π" => Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := D) (A := Ω) (B := R)).toRingHom)
local notation "λ₀" => Spec.algebraMap Ω (Ω ⊗[D] R)
variable {X U : Scheme.{0}} (f : X ⟶ Spec (.of D)) (η : U ⟶ Spec (.of Ω)) (j : U ⟶ X)
  (sq : IsPullback η j (Spec.algebraMap D Ω) f)
  (v : Spec (.of R) ⟶ X) (over : v ≫ f = Spec.algebraMap D R)

include sq over in
/-- The affine chart on the total space restricts to the tensor product
chart on the actual geometric generic member, with its original projection. -/
theorem affineTrait_chartPullback :
    ∃ b : Spec (.of (Ω ⊗[D] R)) ⟶ U, IsPullback (π) b v j := by
  have p : IsPullback (λ₀) (π) (Spec.algebraMap D Ω) (Spec.algebraMap D R) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct D Ω R)
  have w : (λ₀) ≫ Spec.algebraMap D Ω = ((π) ≫ v) ≫ f := by rw [Category.assoc, over, p.w]
  let b := sq.lift (λ₀) ((π) ≫ v) w
  have h₁ : b ≫ η = (λ₀) := sq.lift_fst _ _ _
  have h₂ : b ≫ j = (π) ≫ v := sq.lift_snd _ _ _
  exact ⟨b, (IsPullback.of_right (h₁.symm ▸ over.symm ▸ p) h₂ sq).flip⟩

include sq over in
/-- A dimension bound on the actual geometric generic scheme bounds the
ordinary generic fibre of each of its total-space affine open charts. -/
theorem affineTrait_openChart_dimension [Algebra.IsAlgebraic K Ω] [IsOpenImmersion v] (n : ℕ)
    (bound : topologicalKrullDim U ≤ n) : ringKrullDim (K ⊗[D] R) ≤ n := by
  obtain ⟨b, square⟩ := affineTrait_chartPullback D Ω R f η j sq v over
  have : IsOpenImmersion b := MorphismProperty.of_isPullback (P := @IsOpenImmersion) square inferInstance
  rw [← affineChart_algebraicExtension_dimension D K Ω R, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact b.isOpenEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans bound

end DimensionGrowth.EtaleNearbyCycles
