/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiAdicExcision
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCharacterExcision

/-! Open/closed rank subadditivity for the compact module functor used
in the geometric realization, with the given precision maps and the
actual localization counit and boundary quotient on the compactification. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} {R : Type} [CommRing R] (D : ℕᵒᵖ ⥤ ModSheaf X R) (U : X.Opens) (d : ℕ)
local notation "H" => fourierModuleCohomologyFunctor X R d

@[no_expose] def localizationCohomology : ShortComplex (ℕᵒᵖ ⥤ ModuleCat.{0} R) := by
  let f := Functor.whiskerRight (Functor.whiskerLeft D (extensionByZeroAdjunction (R := R) U.ι).counit) (H)
  let g := Functor.whiskerRight (Functor.whiskerLeft D (openBoundaryQuotient (R := R) U)) (H)
  refine ShortComplex.mk f g ?_
  apply NatTrans.ext
  funext i
  let L := openLocalization U.ι (D.obj i)
  change (H).map L.f ≫ (H).map L.g = 0
  rw [← Functor.map_comp,L.zero,Functor.map_zero]

/-- The open term at a specified precision is the cohomology of the
extension by zero of the restriction at that precision. -/
@[no_expose] def localizationOpenLevel (i : ℕᵒᵖ) :
    (localizationCohomology D U d).X₁.obj i ≅ moduleCohomology (openLocalization U.ι (D.obj i)).X₁ d :=
  Iso.refl _

/-- The outer diagrams use the same coefficient reductions as the original tower. -/
@[no_expose] def localizationOpenDiagram :
    (localizationCohomology D U d).X₁ ≅
      (D ⋙ etaleModuleOpenRestriction U.ι R ⋙ extensionByZero U.ι R) ⋙ (H) :=
  Iso.refl _

@[no_expose] def localizationClosedDiagram :
    (localizationCohomology D U d).X₃ ≅ (D ⋙ constructibleBoundaryFunctor U) ⋙ (H) :=
  Iso.refl _

theorem localizationCohomology_exact (i : ℕᵒᵖ) :
    ((localizationCohomology D U d).map ((evaluation _ _).obj i)).Exact := by
  let L := openLocalization U.ι (D.obj i)
  have ex := shortExact_underlyingAbelian L (openLocalization_shortExact U.ι (D.obj i))
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro y hy
  exact Sheaf.H.longSequence_exact₂ ex y hy

@[no_expose] def localizationMiddleDiagram :
    (localizationCohomology D U d).X₂ ≅ D ⋙ (H) := Iso.refl _

variable {k : Type} [Field k] [Fintype k] {V : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j]

/-- A compactification may be cut along any open. Finiteness of the
open cohomology at each precision suffices to pass this exact sequence
through the inverse limit. Finite-dimensionality and the rank bound
then propagate from the two specialized pieces in the same degree. -/
theorem compactLocalization_finrank (F : ℕᵒᵖ ⥤ ModSheaf V (Integral k))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    let T := F ⋙ extensionByZero j (Integral k)
    let C := localizationCohomology T U d
    let E := ModuleCat.extendScalars (specialize k ι ψ)
    (∀ i, Finite (C.X₁.obj i)) → Module.Finite Coeff (E.obj (limit C.X₁)) →
      Module.Finite Coeff (E.obj (limit C.X₃)) →
      Module.Finite Coeff (E.obj (limit (F ⋙ fourierCompactModuleFunctor j (Integral k) d))) ∧
      finrank Coeff (E.obj (limit (F ⋙ fourierCompactModuleFunctor j (Integral k) d))) ≤
        finrank Coeff (E.obj (limit C.X₁)) + finrank Coeff (E.obj (limit C.X₃)) := by
  intro T C E _ left right
  exact specializedExcision_finrank C (localizationCohomology_exact T U d) ι ψ left right

end DimensionGrowth.BettiPhaseGraph
