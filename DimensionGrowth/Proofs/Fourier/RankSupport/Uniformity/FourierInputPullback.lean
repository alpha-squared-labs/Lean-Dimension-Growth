/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.EtaleModuleFunctoriality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineTopLisse

/-! Ordinary bounds and constructibility of parameter coefficients after
pullback to the outer pair. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable {Λ : Type} [CommRing Λ] [Finite Λ] {X Y : Scheme.{0}} (b : X ⟶ Y)
local notation "Sh" T => EtaleModules.{0,0} Λ T

omit [Finite Λ] in
/-- One common big étale site for source and target proves preservation of
the canonical constructible-sheaf predicate under arbitrary scheme pullback. -/
theorem constructible_inverseImage (M : Sh Y) (co : IsConstructibleEtaleModule Λ M) :
    IsConstructibleEtaleModule Λ ((etaleModuleInverseImage.{0,0} Λ b).obj M) := by
  let B := BigEtaleSite.ofSet ({X,Y} : Set Scheme.{0})
  have hx : B.Contains X := BigEtaleSite.contains_ofSet _ (by simp)
  have hy : B.Contains Y := BigEtaleSite.contains_ofSet _ (by simp)
  let f : B.obj X hx ⟶ B.obj Y hy := ObjectProperty.homMk b
  have h := (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hy M).mp co
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hx _).mpr
    (isConstructibleEtaleModule_inverseImage B Λ f h)

/-- Pullback preserves the specified lower and upper ordinary bounds and
constructibility of every cohomology sheaf in the interval. -/
theorem inverseImage_boundedConstructible (M : DerivedCategory.Plus (Sh Y)) (lo : ℤ) (n : ℕ)
    (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (Sh Y) d).obj M)) :
    let N := (etaleModuleDerivedInverseImagePlus.{0,0} Λ b).obj M
    N.IsGE lo ∧ N.IsLE (lo+n) ∧ ∀ d, lo ≤ d → d ≤ lo+n →
      IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (Sh X) d).obj N) := by
  obtain ⟨l,h,_⟩ := inverseImage_boundedFinite b M lo n lower upper co
  refine ⟨l,h,fun d l h ↦ ?_⟩
  have := constructible_inverseImage b _ (co d l h)
  exact (IsConstructibleEtaleModule Λ).prop_of_iso (etaleModuleInverseImageHomologyIso Λ b M d) this

end DimensionGrowth.Fourier
