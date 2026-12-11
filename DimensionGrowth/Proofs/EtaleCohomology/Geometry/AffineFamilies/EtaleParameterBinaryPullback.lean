/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterBinaryVanishing

/-! SGA 7 I, Exposé I, 4.2(ii). Ind-étale vanishing with coefficients
pulled from a chart along the actual composite of ring maps. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open DimensionGrowth.EtaleCompactSections
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [HenselianLocalRing D] [IsSepClosed (ResidueField D)] (k : ℕ)
local notation "K" => FractionRing D
local notation "P" => MvPolynomial (Fin k) K
local notation "L₀" => FractionRing P
local notation "E" => FractionRing (geometricParameterRing D k)
local notation "Ξ" => parameterConstantExtension D k
local instance factorParameterField : Field Ξ := (parameterConstantExtension_isField D k).toField
local instance factorParameterExtensionAlgebra : Algebra E Ξ := Algebra.TensorProduct.rightAlgebra
local instance factorParameterFractionAlgebra : Algebra L₀ Ξ := ((algebraMap E Ξ).comp (algebraMap L₀ E)).toAlgebra
variable (A : Type) [CommRing A] [Algebra (FractionRing D) A] [Algebra.FiniteType (FractionRing D) A]
  [Algebra (MvPolynomial (Fin k) (FractionRing D)) A]
  [IsScalarTower (FractionRing D) (MvPolynomial (Fin k) (FractionRing D)) A]
/-- The projected affine model, with the ring structure used in the
binary vanishing theorem. -/
abbrev binaryProjectionModelRing := CommRingCat.of (Ξ ⊗[L₀] (L₀ ⊗[P] A))
local notation "C" => ↥(binaryProjectionModelRing D k A)
local instance factorCoordinateRing : CommRing (C) := (binaryProjectionModelRing D k A).commRing

variable {Λ : Type} [CommRing Λ]
local notation "N" => ModuleCat.{0} Λ
local notation:max "sections" V:arg => (sheafSections (Scheme.smallEtaleTopology V) (N)).obj (op (baseObject V))

/-- The dimension bound on an affine ring, with coefficients pulled back
along the composite of an affine map and an ind-étale map. -/
def affineBinaryFactorBound (Λ : Type) [CommRing Λ] (M : CommRingCat.{0}) (d : ℕ) : Prop :=
  ∀ (S T : CommRingCat.{0}) (c : S ⟶ M) (g : M ⟶ T) (f : S ⟶ T), c ≫ g = f →
    (letI := g.hom.toAlgebra; StacksDraft.IndEtale M T) →
    ∀ (F : Sheaf (Spec S).smallEtaleTopology (ModuleCat.{0} Λ)) (a q : ℕ),
      2^a • 𝟙 F = 0 → d < q →
      IsZero ((((sheafSections (Spec T).smallEtaleTopology (ModuleCat.{0} Λ)).obj (op (baseObject _))).rightDerived q).obj
        ((arithmeticPullback (Spec.map f) (ModuleCat.{0} Λ)).obj F))

/-- Vanishing for the pullback of the original coefficients through a
factorization of the actual coordinate homomorphism. -/
theorem parameterProjection_indEtale_factor_zero {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField D) p] (odd : p ≠ 2) (unit : IsUnit (p : Λ))
    {S T : Type} [CommRing S] [CommRing T]
    [Algebra (C) T] (c : S →+* (C)) (f : S →+* T) (fac : (algebraMap (C) T).comp c = f)
    (indEt : StacksDraft.IndEtale (C) T)
    (F : Sheaf (Spec (.of S)).smallEtaleTopology (ModuleCat.{0} Λ))
    (a : ℕ) (ann : 2^a • 𝟙 F = 0) (d q : ℕ)
    (dim : ringKrullDim A ≤ ((k+d : ℕ) : WithBot ℕ∞)) (high : d < q) :
    IsZero (((sections (Spec (.of T))).rightDerived q).obj
      ((arithmeticPullback (Spec.map (CommRingCat.ofHom f)) (ModuleCat.{0} Λ)).obj F)) := by
  let b := Spec.map (CommRingCat.ofHom c)
  let h := Spec.algebraMap (C) T
  let pull := arithmeticPullback b (ModuleCat.{0} Λ)
  have z := parameterProjection_indEtale_zero D k A odd unit indEt (pull.obj F) a
    (coefficientAnnihilator_map pull ann) d q dim high
  have comp : h ≫ b = Spec.map (CommRingCat.ofHom f) := by
    rw [← Spec.map_comp]
    exact congrArg (fun v : S →+* T ↦ Spec.map (CommRingCat.ofHom v)) fac
  let e := ((arithmeticPullbackComp (ModuleCat.{0} Λ) h b).app F).symm ≪≫
    eqToIso (congrArg (fun v ↦ (arithmeticPullback v (ModuleCat.{0} Λ)).obj F) comp)
  exact z.of_iso (((sections (Spec (.of T))).rightDerived q).mapIso e.symm)

/-- The bound is intrinsic to the projected coordinate ring. -/
theorem parameterProjection_factorBound {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p]
    (odd : p ≠ 2) (unit : IsUnit (p : Λ)) (d : ℕ) (dim : ringKrullDim A ≤ ((k+d : ℕ) : WithBot ℕ∞)) :
    affineBinaryFactorBound Λ (binaryProjectionModelRing D k A) d := by
  intro S T c g f comp ind F a q ann high
  let := g.hom.toAlgebra
  exact parameterProjection_indEtale_factor_zero D k A odd unit c.hom f.hom (congrArg (fun m : S ⟶ T ↦ m.hom) comp)
    ind F a ann d q dim high

end DimensionGrowth.EtaleNearbyCycles
