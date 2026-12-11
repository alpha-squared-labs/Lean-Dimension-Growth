/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedSupportImage
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveInteriorExcision
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientAnnihilator
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius

/-! Excision of a positive-dimensional closed boundary in the interior of
a compactification. The localization quotient is computed on the actual
closed supporting scheme, including when the boundary acquires points at infinity. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections
open EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {U V W X : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
namespace BoundaryCoefficients
scoped instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology AddCommGrpCat.{1} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
scoped instance (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology AddCommGrpCat.{1}) := by
  let := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology AddCommGrpCat.{1}
  let := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} S.smallEtaleTopology AddCommGrpCat.{1}
  exact hasExt_of_enoughInjectives.{1} _
end BoundaryCoefficients
open scoped BoundaryCoefficients

/-- Convert the Stacks cohomological dimension bound into vanishing for
actual module coefficients in the original universe. -/
theorem closedBoundary_vanishing [CompactSpace W] [QuasiSeparatedSpace W] (F : Sheaf W.smallEtaleTopology M)
    (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0) (d q : ℕ)
    (cd : W.etaleCohomologicalDimension ≤ d) (high : d < q) :
    Subsingleton (Sheaf.H.{0} (underlyingAbelian F) q) := by
  have van := (W.etaleCohomologicalDimension_le_iff d).mp cd _
    (coefficientAnnihilator_liftedTorsion F N pos ann) q (by exact_mod_cast high)
  exact (EtaleSiteComparison.smallEtaleClassLift (underlyingAbelian F) q).injective.subsingleton

variable (u : U ⟶ V) (j : V ⟶ X) [IsOpenImmersion u] [IsOpenImmersion j]
    (i : W ⟶ X) [IsClosedImmersion i]

omit [IsClosedImmersion i] in
/-- On the complement of the closed supporting scheme, the two open
extensions already agree on geometric stalks. -/
theorem interiorBoundary_quotientSupport
    (support : ∀ v : V, v ∉ Set.range u → j v ∈ Set.range i)
    (F : Sheaf V.smallEtaleTopology M) (x : X) (out : x ∉ Set.range i) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      (openLocalization (u ≫ j) ((extensionByZero j R).obj F)).X₃) := by
  let G := (extensionByZero j R).obj F
  let L := openLocalization (u ≫ j) G
  let P := Scheme.pointSmallEtale (geometricPoint x)
  by_cases h : x ∈ Set.range (u ≫ j)
  · exact openLocalization_zero_on_open _ _ G (by simpa using h)
  · have := openLocalization_boundary_isIso (u ≫ j) (geometricPoint x) G (by simpa using h)
    have zero : IsZero (P.sheafFiber.obj G) := by
      apply extensionByZero_boundary j F x
      rintro ⟨v,rfl⟩
      exact out (support v (fun ⟨a,eq⟩ ↦ h ⟨a,congrArg j eq⟩))
    exact zero.of_iso (asIso (P.sheafFiber.map L.g)).symm

/-- If the interior boundary is supported on a closed scheme of
cohomological dimension at most d, the canonical localization map is a
bijection in every degree at least d+2. -/
theorem interiorBoundary_localizationBijective [CompactSpace W] [QuasiSeparatedSpace W]
    (support : ∀ v : V, v ∉ Set.range u → j v ∈ Set.range i)
    (F : Sheaf V.smallEtaleTopology M) (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0)
    (d q : ℕ) (cd : W.etaleCohomologicalDimension ≤ d) (high : d < q) :
    Function.Bijective (Sheaf.H.map ((sheafCompose X.smallEtaleTopology
      (forget₂ M AddCommGrpCat.{0})).map (openLocalization (u ≫ j) ((extensionByZero j R).obj F)).f) (q+1)) := by
  let G := (extensionByZero j R).obj F
  let L := openLocalization (u ≫ j) G
  let Q := L.X₃
  have : (extensionByZero j R).IsLeftAdjoint := (extensionByZeroAdjunction j).isLeftAdjoint
  have : PreservesBinaryBiproducts (extensionByZero j R) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (extensionByZero j R).Additive := Functor.additive_of_preservesBinaryBiproducts _
  have gz : N • 𝟙 G = 0 := coefficientAnnihilator_map (extensionByZero j R) ann
  have : Epi L.g := (openLocalization_shortExact _ G).epi_g
  have qz : N • 𝟙 Q = 0 := coefficientAnnihilator_epi L.g gz
  have : (arithmeticPullback i M).Additive := (arithmeticPullback i M).additive_of_preserves_binary_products
  have van (b : ℕ) (hb : d < b) : Subsingleton (Sheaf.H.{0} (underlyingAbelian Q) b) := by
    have := closedBoundary_vanishing ((arithmeticPullback i M).obj Q) N pos
      (coefficientAnnihilator_map (arithmeticPullback i M) qz) d b cd hb
    exact (closedSupport_cohomology i Q (interiorBoundary_quotientSupport u j i support F) b).injective.subsingleton
  have seq := EtaleLinearHom.shortExact_underlyingAbelian L (openLocalization_shortExact _ G)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨b,hb⟩ := Sheaf.H.longSequence_exact₁ seq x hx (n₀ := q) rfl
    rw [← hb,(van q high).elim b 0,map_zero]
  · intro x
    exact Sheaf.H.longSequence_exact₂ seq x ((van (q+1) (by omega)).elim _ 0)

/-- Excision with the original sheaf restricted to the smaller open, on
the same compactification and for its actual finite coefficient ring. -/
def compactCohomology_interiorBoundary [CompactSpace W] [QuasiSeparatedSpace W]
    (support : ∀ v : V, v ∉ Set.range u → j v ∈ Set.range i)
    (F : Sheaf V.smallEtaleTopology M) (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0)
    (d q : ℕ) (cd : W.etaleCohomologicalDimension ≤ d) (high : d < q) :
    compactCohomology j F (q+1) ≃+ compactCohomology (u ≫ j) ((arithmeticPullback u M).obj F) (q+1) := by
  let L := openLocalization (u ≫ j) ((extensionByZero j R).obj F)
  let A := sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
  let e := AddEquiv.ofBijective (Sheaf.H.map (A.map L.f) (q+1))
    (interiorBoundary_localizationBijective u j i support F N pos ann d q cd high)
  let H := extensionByZero (u ≫ j) R ⋙ sheafCompose X.smallEtaleTopology
    (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0,0} X.smallEtaleTopology (q+1)
  exact e.symm.trans (H.mapIso (sharedOpen_restrictExtension u j F)).addCommGroupIsoToAddEquiv

end DimensionGrowth.EtaleCompactSections
