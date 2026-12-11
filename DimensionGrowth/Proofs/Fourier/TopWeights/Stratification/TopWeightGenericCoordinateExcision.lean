/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothCoordinates
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericDenseOpenImages
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothLocus
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension

/-! The affine-line projection and its closed complement for compact
excision, allowing a prescribed later shrink of the middle scheme. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

/-- A positive-dimensional integral smooth piece has a dense affine
coordinate chart. After a nonempty affine shrink of the middle affine
line, the inner arrow is the actual pullback. Its closed complement in
the original source has strictly smaller generic fibre dimension. -/
theorem exists_smoothCoordinate_with_closedBoundary {X S : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
    [IsIntegral S] [IsAffine S] (r : ℕ) (f : X ⟶ S) [SmoothOfRelativeDimension (r+1) f] :
    ∃ O : X.Opens, IsAffineOpen O ∧ (O : Set X).Nonempty ∧
      ∃ g : O.toScheme ⟶ 𝔸(ULift (Fin 1); S), SmoothOfRelativeDimension r g ∧ IsAffineHom g ∧ IsDominant g ∧
        g ≫ 𝔸(ULift (Fin 1); S) ↘ S = O.ι ≫ f ∧
        ∀ V : (𝔸(ULift (Fin 1); S)).Opens, IsAffineOpen V → (V : Set (𝔸(ULift (Fin 1); S))).Nonempty →
          let W := g ⁻¹ᵁ V
          let j := W.ι ≫ O.ι
          let h := V.ι ≫ 𝔸(ULift (Fin 1); S) ↘ S
          Nonempty W.toScheme ∧ IsAffine W.toScheme ∧ IsAffineHom (g ∣_ V) ∧
            SmoothOfRelativeDimension r (g ∣_ V) ∧ SmoothOfRelativeDimension 1 h ∧ IsAffineHom h ∧
            IsPullback W.ι (g ∣_ V) g V.ι ∧ (g ∣_ V) ≫ h = j ≫ f ∧
            ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧ Set.range j.base = (Set.range i.base)ᶜ ∧
              topologicalKrullDim ((i ≫ f).fiber (genericPoint S)) < (↑(r+1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨O,aff,ne,g,sm,dom,fac⟩ := Fourier.exists_dominant_smoothCoordinate r f
  have : IsAffine O.toScheme := aff
  have : IsAffineHom g := inferInstance
  refine ⟨O,aff,ne,g,sm,inferInstance,dom,fac,?_⟩
  intro V affV neV
  let W := g ⁻¹ᵁ V
  let j := W.ι ≫ O.ι
  let U := j.opensRange
  have : IsAffine V.toScheme := affV
  have : IsAffineHom (g ∣_ V) := inferInstance
  have : IsAffine W.toScheme := isAffine_of_isAffineHom (g ∣_ V)
  have nw : Nonempty W.toScheme := by
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := (show Dense (Set.range g.base) from dom.denseRange).exists_mem_open V.isOpen neV
    exact ⟨⟨z,hz⟩⟩
  have nonemptyU : (U : Set X).Nonempty := Set.range_nonempty j.base
  have sq := (isPullback_morphismRestrict g V).flip
  have inner : SmoothOfRelativeDimension r (g ∣_ V) := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq sm
  have outer : SmoothOfRelativeDimension 1 (V.ι ≫ 𝔸(ULift (Fin 1); S) ↘ S) :=
    SmoothOfRelativeDimension.etale_comp _ _ _
  refine ⟨nw,inferInstance,inferInstance,inner,outer,inferInstance,sq,?_,?_⟩
  · rw [←Category.assoc,morphismRestrict_ι,Category.assoc,fac,Category.assoc]
  · let J := Scheme.IdealSheafData.vanishingIdeal (⟨(U : Set X)ᶜ,U.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds X)
    let i := J.subschemeι
    have ran : Set.range i.base = (U : Set X)ᶜ := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
    refine ⟨_,i,inferInstance,by rw [ran,compl_compl]; rfl,?_⟩
    exact Fourier.fiberDimension_closedComplement_lt f _ U i ran (r+1)
      (topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension (r+1) f _)
      (Fourier.dense_sourceOpen_genericFiber f U (U.isOpen.dense nonemptyU))

end DimensionGrowth
