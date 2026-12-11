/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerverseLineSupport
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLineConstructibleHeart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import Mathlib.AlgebraicGeometry.FunctionField

/-! The punctual torsion subobject of a constructible sheaf and its right orthogonal quotient. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
private theorem kernelImage_shortExact {A : Type*} [Category* A] [Abelian A] {M N : A} (u : M ⟶ N) :
    (ShortComplex.mk (kernel.ι u) (Abelian.factorThruImage u) (by
      rw [← cancel_mono (Abelian.image.ι u),Category.assoc,Abelian.image.fac,kernel.condition,zero_comp])).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (isKernelOfComp (Abelian.image.ι u) u
        (kernelIsKernel u) _ (Abelian.image.fac u)) }

variable (Λ : Type) [CommRing Λ] [Finite Λ] {X : Scheme.{0}}
  [IsNoetherian X] [IsIntegral X] [IsNormal X]

/-- Every constructible finite-coefficient sheaf has a punctual subobject whose quotient
admits only zero maps from punctual constructible sheaves. -/
theorem constructiblePunctualDecomposition (F : EtaleModules.{0,0} Λ X)
    (hc : IsConstructibleEtaleModule Λ F) :
    ∃ S : ShortComplex (EtaleModules.{0,0} Λ X), S.X₂ = F ∧ S.ShortExact ∧
      IsConstructibleEtaleModule Λ S.X₁ ∧ IsConstructibleEtaleModule Λ S.X₃ ∧
      IsPunctualEtaleModule Λ S.X₁ ∧ ∀ (P : EtaleModules.{0,0} Λ X),
        IsConstructibleEtaleModule Λ P → IsPunctualEtaleModule Λ P → ∀ f : P ⟶ S.X₃, f = 0 := by
  obtain ⟨V,ne,loc,_⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule Λ hc hc
  have : Nonempty V.toScheme := ne.to_subtype
  let I := etaleModuleInverseImage.{0,0} Λ V.ι
  let adj := etaleModuleInverseImageAdj.{0,0} Λ V.ι
  let u := adj.unit.app F
  have w : kernel.ι u ≫ Abelian.factorThruImage u = 0 := by
    rw [← cancel_mono (Abelian.image.ι u), Category.assoc, Abelian.image.fac, kernel.condition, zero_comp]
  let S : ShortComplex (EtaleModules.{0,0} Λ X) := ShortComplex.mk (kernel.ι u) (Abelian.factorThruImage u) w
  have ex : S.ShortExact := kernelImage_shortExact u
  let C : ObjectProperty (EtaleModules.{0,0} Λ X) := IsConstructibleEtaleModule (X := X) Λ
  have : C.IsSerreClass := constructibleSerre Λ X
  have : Mono S.f := ex.mono_f
  have : Epi S.g := ex.epi_g
  refine ⟨S,rfl,ex,?_,?_,?_,?_⟩
  · exact C.prop_of_mono S.f hc
  · exact C.prop_of_epi S.g hc
  · have hm : Mono (I.map u) := @IsSplitMono.mono _ _ _ _ _ (IsSplitMono.mk'
      ⟨adj.counit.app (I.obj F),adj.left_triangle_components F⟩)
    have : PreservesFiniteLimits I := etaleModuleInverseImage_preservesFiniteLimits Λ V.ι
    have hz := (@isZero_kernel_of_mono _ _ _ _ _ _ hm _).of_iso (PreservesKernel.iso I u)
    exact ⟨V.toScheme,V.ι,inferInstance,inferInstance,hz⟩
  · intro P cP pP f
    have pV : IsPunctualEtaleModule Λ (I.obj P) := by
      apply (punctual_iff_genericStalks Λ _ (isConstructibleEtaleModule_etaleModuleInverseImage Λ V.ι P cP)).mpr
      intro s hs
      apply (isZero_perverseStalk_pullback_iff Λ V.ι s P).mpr
      apply (punctual_iff_genericStalks Λ P cP).mp pP (s.map V.ι)
      change V.ι (s.hom default) = _
      rw [hs,genericPoint_eq_of_isOpenImmersion V.ι]
    apply (cancel_mono (Abelian.image.ι u)).mp
    rw [zero_comp]
    apply (adj.homEquiv P (I.obj F)).symm.injective
    simp only [adj.homEquiv_counit,Functor.map_zero,zero_comp]
    exact pV.eq_zero_of_isLocallyConstantWith _ loc _
end DimensionGrowth.Fourier
