/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryCompactLayers

/-! One test on the untwisted prime-field layers of the actual additive
torsor suffices for all finite binary coefficient algebras. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Fintype k] {Λ A : Type} [CommRing Λ] [Finite Λ] (ρ : ZMod 2 →+* Λ)
  [CommRing A] (r : A) {U W S : Scheme.{0}} (h : U ⟶ Spec (.of A)) (g : W ⟶ Spec (.of A))
  (j : CompactificationOf (Over.mk g)) (f : U ⟶ S)

/-- The same unweighted canonical torsor, the same compactification and the
same two degrees suffice for every scalar extension of the initial binary sheaf. -/
theorem untwistedOpenTorsorLayers_of_binary
    (F : EtaleModules.{0,0} Λ W) (G : EtaleModules.{0,0} (ZMod 2) W)
    (e : BinaryLayerComparison ρ F G) (on : UntwistedOpenTorsorLayers k (ZMod 2) r h g j f G) :
    UntwistedOpenTorsorLayers k Λ r h g j f F := by
  obtain ⟨J,on⟩ := on
  let v := pullback.snd (Stacks.ArtinSchreier.coverHom k A r) h
  refine ⟨J,fun q i ↦ ?_⟩
  let Fq := BinaryLayerComparison.compact ρ e g j q
  let Uq := BinaryLayerComparison.inverseImage ρ Fq h
  let Vq := BinaryLayerComparison.inverseImage ρ Uq v
  exact BinaryLayerComparison.lisse ρ (BinaryLayerComparison.compact ρ Vq (v ≫ f) J i) (on q i)

include ρ in
/-- The actual quadratic coefficient on a signed cell admits this comparison
before either compact integration, for any finite binary coefficient algebra. -/
theorem untwistedKummerTorsorLayers_of_binary {R : Type} [CommRing R] (u : R)
    (et : Algebra.Etale R (KummerSign.Cover u)) (t : W ⟶ Spec (.of R))
    (on : UntwistedOpenTorsorLayers k (ZMod 2) r h g j f
      ((etaleModuleInverseImage.{0,0} (ZMod 2) t).obj (finiteKummerCoefficient u et (ZMod 2)))) :
    UntwistedOpenTorsorLayers k Λ r h g j f ((etaleModuleInverseImage.{0,0} Λ t).obj (finiteKummerCoefficient u et Λ)) :=
  untwistedOpenTorsorLayers_of_binary k ρ r h g j f _ _
    (BinaryLayerComparison.inverseImage ρ (finiteKummerLayerComparison ρ u et) t) on

end DimensionGrowth.Fourier
