/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTriangleFrobeniusSpectra
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleStalkFrobeniusPowers

/-! The arithmetic open-closed spectral identity at a finite-field point, with
geometric Frobenius acting on the direct image of the localization triangle. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {U X Y : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ Y)
  {E K Ω : Type} [Field E] [Field K] [Fintype K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  [Algebra.IsAlgebraic K Ω] (c : Spec (.of K) ⟶ Y)
  (L : ModuleCat.{0} E ⥤ ModuleCat.{0} ℂ) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The action is that of the geometric Frobenius of the actual rational
point. In each degree the difference between the open plus closed spectra
and the entire space consists of the two connecting-image spectra. -/
theorem arithmeticLocalization_spectra (M : Sheaf X.smallEtaleTopology (ModuleCat.{0} E)) :
    let G := (rationalGeometricPoint (Ω:=Ω) c).sheafFiber (A:=ModuleCat E) ⋙ L
    let g := (FiniteField.frobeniusAlgEquivOfAlgebraic K Ω)⁻¹
    let φ : G ⟶ G := Functor.whiskerRight (rationalPointAutomorphism c g).sheafFiber L
    let D := directImageLocalizationTriangle j f M
    let H (a : ℤ) := DerivedCategory.homologyFunctor (Sheaf Y.smallEtaleTopology (ModuleCat.{0} E)) a
    ∀ (i₀ i i₁ : ℤ) (prev : i₀+1=i) (next : i+1=i₁),
    ∀ [Module.Finite ℂ (G.obj ((H i₀).obj D.obj₃))] [Module.Finite ℂ (G.obj ((H i).obj D.obj₁))]
      [Module.Finite ℂ (G.obj ((H i).obj D.obj₂))] [Module.Finite ℂ (G.obj ((H i).obj D.obj₃))]
      [Module.Finite ℂ (G.obj ((H i₁).obj D.obj₁))],
    (realizedFrobenius G φ ((H i).obj D.obj₁)).spectrum + (realizedFrobenius G φ ((H i).obj D.obj₃)).spectrum =
      (realizedFrobenius G φ ((H i).obj D.obj₂)).spectrum +
      (realizedFrobeniusMap G φ (DerivedCategory.HomologySequence.δ D i₀ i prev)).imageSpectrum +
      (realizedFrobeniusMap G φ (DerivedCategory.HomologySequence.δ D i i₁ next)).imageSpectrum := by
  intro G g φ D H i₀ i i₁ prev next f₀ f₁ f₂ f₃ f₄
  let : G.Additive := G.additive_of_preserves_binary_products
  exact triangle_frobenius_spectra G φ D (directImageLocalizationTriangle_distinguished j f M) i₀ i i₁ prev next

end DimensionGrowth.Deligne
