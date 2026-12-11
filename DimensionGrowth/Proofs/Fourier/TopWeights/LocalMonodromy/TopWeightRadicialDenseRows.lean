/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightSourcePieceBaseChange
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightCommonRealizableOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightRadicialOrderDescent
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceEquivalence

/-! Descent of a good parameter open for actual coefficient-order towers;
the upstairs chart and the marked points may be chosen independently. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X Y : Scheme.{0}} [IsIntegral X] [IsNormal X] [IsIntegral Y]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (g : Y ⟶ X) [IsFinite g] [UniversalHomeomorphism g]
local instance : LocallyOfFiniteType g := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g).mp inferInstance).2
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" j:arg => etaleModuleInverseImage.{0,0} (O) (j)

/-- For any family of rows, one good normal open on the finite radicial
cover supplies a nonempty affine open downstairs, on which the original
families are finite lisse and realizable at every mark. -/
theorem exists_finiteRealizableOpen_of_radicial {Q : Type}
    (D : Q → ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X)
    (V : Y.Opens) [IrreducibleSpace V.toScheme] [IsNormal V.toScheme] (v : GeometricPoint V.toScheme)
    (good : ∀ q, finiteRealizableOnOpen ι ψ (g ≫ f) (D q ⋙ pull g) V v) :
    ∃ W : X.Opens, IsAffineOpen W ∧ (W : Set X).Nonempty ∧ IsIntegral W.toScheme ∧ ∀ [IrreducibleSpace W.toScheme] (x : GeometricPoint W.toScheme) (q : Q),
      finiteRealizableOnOpen ι ψ f (D q) W x := by
  classical
  have home := UniversalHomeomorphism.universally_isHomeomorph (f:=g) _ _ _ IsPullback.of_id_snd
  let y₀ : V.toScheme := Classical.choice IrreducibleSpace.toNonempty
  let image : X.Opens := ⟨g '' (V : Set Y),home.isOpenMap _ V.isOpen⟩
  have inImage : g y₀.val ∈ image := Set.mem_image_of_mem _ y₀.property
  obtain ⟨W,aff,hW,sub⟩ := exists_isAffineOpen_mem_and_subset inImage
  let U := g ⁻¹ᵁ W
  have small : U ≤ V := by
    rintro z hz
    obtain ⟨b,hb,eq⟩ := sub hz
    exact home.injective eq ▸ hb
  have : Nonempty U.toScheme := ⟨⟨y₀.val,hW⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsNormal U.toScheme := isNormal_of_isOpenImmersion (Y.homOfLE small)
  let u := geometricPointAt U.toScheme ⟨y₀.val,hW⟩
  let h := g ∣_ W
  have : IsFinite h := inferInstanceAs (IsFinite (g ∣_ W))
  have : UniversalHomeomorphism h := Stacks.Etale.universalHomeomorphism_of_isPullback (isPullback_morphismRestrict g W)
  have base : U.ι ≫ (g ≫ f) = h ≫ (W.ι ≫ f) := by rw [←Category.assoc,←Category.assoc,morphismRestrict_ι]
  have : Nonempty W.toScheme := ⟨⟨g y₀.val,hW⟩⟩
  refine ⟨W,aff,⟨g y₀.val,hW⟩,isIntegral_of_isOpenImmersion W.ι,?_⟩
  intro irW x q
  have onU := finiteRealizableOnOpen_of_le ι ψ (g ≫ f) (D q ⋙ pull g) U V small u v (good q)
  let e := inverseImageTower_squareIso (D q) g U.ι W.ι h (morphismRestrict_ι g W).symm
  obtain ⟨lu,ru⟩ := finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal u (U.ι ≫ (g ≫ f)) e onU.1 onU.2
  simp only [base] at ru
  exact finiteRealizable_radicialDescent ι ψ isGeometricallyUnibranch_of_isNormal isGeometricallyUnibranch_of_isNormal
    x h u (D q ⋙ pull W.ι) (W.ι ≫ f) lu ru

end DimensionGrowth.Deligne
