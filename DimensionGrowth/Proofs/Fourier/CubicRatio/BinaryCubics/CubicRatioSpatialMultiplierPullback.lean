/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialMultiplierFrame
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularMultiplierAmplitude
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialRankTransfer

/-! Pullback of the original finite-precision Artin–Schreier coefficient
along the spatial conic cover of the count with a plane in the base. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.CubicRatio
open BettiPhaseGraph EllipticArtinSchreier KummerSign RatioLeray RatioChart
  ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual weighted character sheaf in a multiplier compact row
commutes with evaluation along a homomorphism of ground-field algebras. -/
theorem spatialRatio_characterPullback {k Λ A T : Type} [Field k] [Fintype k] [CommRing Λ] [Finite Λ]
    [CommRing A] [CommRing T] [Algebra k A] [Algebra k T]
    (χ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (Stacks.ArtinSchreier.cover k (Polynomial k) Polynomial.X))
    (f : A →ₐ[k] T) (z : A) :
    Nonempty (((etaleModuleInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom f.toRingHom))).obj
      (projectMultiplierPhase χ z)) ≅ projectMultiplierPhase χ (f z)) := by
  obtain ⟨a⟩ := multiplierPhaseCharacterIso χ B o z (Stacks.ArtinSchreier.etale_ring k z)
  obtain ⟨b⟩ := multiplierPhaseCharacterIso χ B o (f z) (Stacks.ArtinSchreier.etale_ring k (f z))
  let e := Spec.map (CommRingCat.ofHom f.toRingHom)
  let v := multiplierConstantMap (F:=k) z
  let v' := multiplierConstantMap (F:=k) (f z)
  let M := affineLineArtinSchreierSheaf k Λ χ B o
  have eq : e ≫ v = v' := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x <;> simp [CommRingCat.hom_comp]
  refine ⟨(etaleModuleInverseImage.{0,0} Λ e).mapIso a ≪≫
    ((etaleModuleInverseImageCompIso Λ e v).app M).symm ≪≫
    eqToIso (congrArg (fun g ↦ (etaleModuleInverseImage.{0,0} Λ g).obj M) eq) ≪≫ b.symm⟩

end DimensionGrowth.CubicRatio
