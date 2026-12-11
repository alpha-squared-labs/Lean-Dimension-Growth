/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiRegularStalkFiniteness
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseLevelFiniteness
public import Mathlib.GroupTheory.QuotientGroup.Finite

/-! Integral finite generation and specialization on the two terms of
compact localization at any open of the prescribed proper model. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}}
local notation "Λ" => Integral k
local notation "part" U:arg => etaleModuleOpenRestriction (Scheme.Opens.ι U) (Λ) ⋙ extensionByZero (Scheme.Opens.ι U) (Λ)

omit [Fintype k] in
/-- On either side of the localization the stalk diagram still consists
of the regular integral coefficient tower or of zero. -/
theorem regularOrZero_localization (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (hD : RegularOrZeroStalks D) (U : X.Opens) :
    RegularOrZeroStalks (D ⋙ (part U)) ∧ RegularOrZeroStalks (D ⋙ constructibleBoundaryFunctor U) := by
  constructor <;> intro Ω _ _ p
  · let Φ := (Scheme.pointSmallEtale p).sheafFiber (A := ModuleCat.{0} (Λ))
    by_cases h : p default ∈ Set.range U.ι
    · let g := Functor.whiskerRight (Functor.whiskerLeft D (extensionByZeroAdjunction (R := Λ) U.ι).counit) Φ
      have : ∀ a, IsIso (g.app a) := fun a ↦ localization_interior_isIso U.ι (D.obj a) p h
      have := NatIso.isIso_of_isIso_app g
      rcases hD Ω p with r | z
      · exact .inl ⟨r.some ≪≫ (asIso g).symm⟩
      · exact .inr (z.of_iso (asIso g))
    · exact .inr ((Functor.isZero_iff _).mpr fun i ↦ extensionByZero_geometricBoundary U.ι _ p h)
  · let Φ := (Scheme.pointSmallEtale p).sheafFiber (A := ModuleCat.{0} (Λ))
    by_cases h : p default ∈ Set.range U.ι
    · exact .inr ((Functor.isZero_iff _).mpr fun i ↦ openLocalization_zero_on_open U.ι p (D.obj i) h)
    · let g := Functor.whiskerRight (Functor.whiskerLeft D (openBoundaryQuotient (R := Λ) U)) Φ
      have : ∀ a, IsIso (g.app a) := fun a ↦ openLocalization_boundary_isIso U.ι p (D.obj a) h
      have := NatIso.isIso_of_isIso_app g
      rcases hD Ω p with r | z
      · exact .inl ⟨r.some ≪≫ asIso g⟩
      · exact .inr (z.of_iso (asIso g).symm)

private theorem boundary_finite {R : Type} [CommRing R] (U : X.Opens) (F : ModSheaf X R) (d : ℕ)
    (whole : Finite (moduleCohomology F d)) (next : Finite (moduleCohomology (openLocalization U.ι F).X₁ (d+1))) :
    Finite (moduleCohomology (openLocalization U.ι F).X₃ d) := by
  let L := openLocalization U.ι F
  let T := L.map (sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}))
  let ex := shortExact_underlyingAbelian L (openLocalization_shortExact U.ι F)
  let f := Sheaf.H.map.{0} T.g d
  let g := Sheaf.H.δ.{0} ex d (d+1) rfl
  have h := (ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₃'.{0} ex d (d+1) rfl)
  let : Fintype (Sheaf.H.{0} T.X₂ d) := @Fintype.ofFinite _ whole
  let : Fintype (Sheaf.H.{0} T.X₁ (d+1)) := @Fintype.ofFinite _ next
  let := AddGroup.fintypeOfKerEqRange f g h.addMonoidHom_ker_eq
  exact inferInstanceAs (Finite (Sheaf.H.{0} T.X₃ d))

/-- All three specialized groups are finite-dimensional and the actual
localization maps bound the middle rank by the sum of the outer ranks. -/
@[expose] def FiniteCompactExcision (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (U : X.Opens) (d : ℕ)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop :=
  let Z := localizationCohomology D U d
  let E := ModuleCat.extendScalars (specialize k ι ψ)
  let A := E.obj (limit Z.X₁)
  let B := E.obj (limit (D ⋙ fourierModuleCohomologyFunctor X (Λ) d))
  let C := E.obj (limit Z.X₃)
  Module.Finite Coeff A ∧ Module.Finite Coeff B ∧ Module.Finite Coeff C ∧
    finrank Coeff B ≤ finrank Coeff A + finrank Coeff C

theorem regularCompactExcision (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (hD : RegularOrZeroStalks D)
    (ann : ∀ i : ℕᵒᵖ, 2^i.unop • 𝟙 (D.obj i) = 0) (U : X.Opens) (d : ℕ)
    (whole : ∀ i, Finite (moduleCohomology (D.obj i) d))
    (openFin : ∀ i q, Finite (moduleCohomology (openLocalization U.ι (D.obj i)).X₁ q))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : FiniteCompactExcision D U d ι ψ := by
  let Z := localizationCohomology D U d
  let E := ModuleCat.extendScalars (specialize k ι ψ)
  let B := constructibleBoundaryFunctor (R := Λ) U
  let O := part U
  have : (etaleModuleOpenRestriction U.ι (Λ)).Additive := (etaleModuleOpenRestriction U.ι (Λ)).additive_of_preserves_binary_products
  have : (extensionByZero U.ι (Λ)).Additive := (extensionByZeroAdjunction U.ι).left_adjoint_additive
  have : O.Additive := inferInstanceAs ((part U).Additive)
  obtain ⟨ro,rb⟩ := regularOrZero_localization D hD U
  let : Module.Finite Coeff (E.obj (lim.obj ((D ⋙ (part U)) ⋙ fourierModuleCohomologyFunctor X (Λ) d))) := (regularStalks_cohomology_finite (D ⋙ O) ro (fun i ↦ coefficientAnnihilator_map O (ann i))
    d (fun i ↦ openFin i d) ι ψ).2
  let : Module.Finite Coeff (E.obj (lim.obj ((D ⋙ constructibleBoundaryFunctor U) ⋙ fourierModuleCohomologyFunctor X (Λ) d))) := (regularStalks_cohomology_finite (D ⋙ B) rb (fun i ↦ coefficientAnnihilator_map B (ann i))
    d (fun i ↦ boundary_finite U _ d (whole i) (openFin i (d+1))) ι ψ).2
  have left := Module.Finite.equiv ((E.mapIso (lim.mapIso (localizationOpenDiagram D U d))).symm.toLinearEquiv)
  have right := Module.Finite.equiv ((E.mapIso (lim.mapIso (localizationClosedDiagram D U d))).symm.toLinearEquiv)
  have : ∀ i, Finite (Z.X₁.obj i) := by
    intro i
    let : Finite (moduleCohomology (openLocalization U.ι (D.obj i)).X₁ d) := openFin i d
    exact Finite.of_injective _ (localizationOpenLevel D U d i).toLinearEquiv.injective
  have middle := specializedExcision_finrank Z (localizationCohomology_exact D U d) ι ψ left right
  change Module.Finite Coeff (E.obj (limit Z.X₂)) ∧ finrank Coeff (E.obj (limit Z.X₂)) ≤
    finrank Coeff (E.obj (limit Z.X₁)) + finrank Coeff (E.obj (limit Z.X₃)) at middle
  let e := (E.mapIso (lim.mapIso (localizationMiddleDiagram D U d))).toLinearEquiv
  let : Module.Finite Coeff (E.obj (lim.obj (localizationCohomology D U d).X₂)) := middle.1
  exact ⟨left,Module.Finite.equiv e,right,e.finrank_eq ▸ middle.2⟩

end DimensionGrowth.BettiPhaseGraph
