/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCharacterExcision

/-! Remove all ordered pivot opens on the compact integral diagram using
the original localization morphisms, including their maps of precision. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {J : Type} [SmallCategory J] {R : Type} [CommRing R]
local notation "Sh" => ModSheaf X R

/-- The original ordered boundary objects as a diagram in the coefficients. -/
def orderedBoundaryDiagram : List X.Opens → (J ⥤ Sh) → (J ⥤ Sh)
  | [], F => F
  | O :: rest, F => orderedBoundaryDiagram rest (F ⋙ constructibleBoundaryFunctor O)

/-- The natural quotient onto the residual closed part. -/
def orderedBoundaryMap : (us : List X.Opens) → (F : J ⥤ Sh) → F ⟶ orderedBoundaryDiagram us F
  | [], F => 𝟙 F
  | O :: rest, F => Functor.whiskerLeft F (openBoundaryQuotient O) ≫ orderedBoundaryMap rest _

/-- Evaluating the boundary diagram gives the actual iterated localization. -/
theorem orderedBoundary_obj (us : List X.Opens) (F : J ⥤ Sh) (a : J) :
    (orderedBoundaryDiagram us F).obj a = pivotBoundary R us (F.obj a) := by
  induction us generalizing F with
  | nil => rfl
  | cons O us ih => exact ih (F ⋙ constructibleBoundaryFunctor O)

/-- At every precision the pivot quotient has codomain identified with the original iterated
cokernel. -/
theorem orderedBoundaryMap_app (us : List X.Opens) (F : J ⥤ Sh) (a : J) :
    (orderedBoundaryMap us F).app a ≫ eqToHom (orderedBoundary_obj us F a) = pivotQuotient R us (F.obj a) := by
  induction us generalizing F with
  | nil => simp [orderedBoundaryMap,pivotQuotient]
  | cons O us ih =>
    simp only [orderedBoundaryMap,NatTrans.comp_app,Functor.whiskerLeft_app,openBoundaryQuotient_app,pivotQuotient]
    exact (Category.assoc _ _ _).trans (congrArg ((openLocalization O.ι (F.obj a)).g ≫ ·)
      (ih (F ⋙ constructibleBoundaryFunctor O)))

variable {k : Type} [Field k] [Fintype k]
local notation "Λ" => Integral k
local notation "D" => J ⥤ ModSheaf X (Λ)

/-- The two adjacent groups to check on each pivot open, after the
preceding opens have been removed. -/
def orderedOpenFixed (d : ℕ) : List X.Opens → (D) → Prop
  | [], _ => True
  | O :: rest, F =>
    (∀ (i : J) (a : k) (m : ℕ), (m = d ∨ m = d+1) →
      ∀ x : moduleCohomology (openLocalization O.ι (F.obj i)).X₁ m, universal k ℤ_[2] a • x = x) ∧
    orderedOpenFixed d rest (F ⋙ constructibleBoundaryFunctor O)

/-- For any finite ordered family of pivot opens the canonical map to the
common closed complement induces an isomorphism on the specialized limit. -/
theorem orderedOpenExcision (us : List X.Opens) (F : D) (d : ℕ) (fixed : orderedOpenFixed d us F)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsIso ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).map (lim.map
      (Functor.whiskerRight (orderedBoundaryMap us F) (fourierModuleCohomologyFunctor X (Λ) d)))) := by
  let χ := ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)
  let H := fourierModuleCohomologyFunctor X (Λ) d
  induction us generalizing F with
  | nil =>
    simp only [orderedBoundaryMap]
    infer_instance
  | cons O us ih =>
    have one := openExcision_of_fixedCharacter F O d fixed.1 ι ψ nt
    have rest := ih (F ⋙ constructibleBoundaryFunctor O) fixed.2
    change IsIso (χ.map (lim.map (Functor.whiskerRight (_ ≫ _) H)))
    rw [Functor.whiskerRight_comp,lim.map_comp,χ.map_comp]
    infer_instance

end DimensionGrowth.EndpointOrthogonality
