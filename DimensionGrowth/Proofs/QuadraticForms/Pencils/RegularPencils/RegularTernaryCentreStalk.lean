/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleParameterFibre
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactPointGroups
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityChosenCompactComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineRelativeImage

/-! Computing a stalk of compact direct image on a separately specified
Cartesian affine fibre, with its own compactification. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.RegularTernaryCentre
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange EtaleLinearHom
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Finite-exponent terms of an integral diagram may each be computed
on the chosen compactification of the Cartesian geometric fibre. -/
theorem compactHigherStalk_onFibre {R E : Type} [CommRing R] [Field E] [IsSepClosed E]
    {X Y V : Scheme.{0}} {f : X ⟶ Y} {s : Spec (.of E) ⟶ Y} {v : V ⟶ X} {p : V ⟶ Spec (.of E)}
    (sq : IsPullback v p f s) (C : TauCeti.Compactification f) (D : TauCeti.Compactification p)
    {I : Type} [SmallCategory I] (T : I ⥤ ModSheaf X R)
    (ann : ∀ a, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj a) = 0) (a : I) (d : ℕ) :
    Nonempty (↑((Scheme.pointSmallEtale s).sheafFiber.obj ((chartCompactHigherImage C R d).obj (T.obj a))) ≃+
      ↑((fourierCompactModuleFunctor D.j R d).obj ((arithmeticPullback v (ModuleCat.{0} R)).obj (T.obj a)))) := by
  let W := (C.baseChange s).precomp sq.isoPullback.hom sq.isoPullback_hom_snd
  let b := pullback.fst C.p s
  have cart : IsPullback v W.j C.j b := by
    apply (C.isPullback_baseChange s).of_iso' sq.isoPullback (.refl _) (.refl _) (.refl _)
    · simp
    · simp [W]
    · simp [b]
    · simp [b]
  let Q := arithmeticPullback v (ModuleCat.{0} R)
  have cmp := (compactModels_of_baseChange W D (T ⋙ Q) (fun i ↦ by
    obtain ⟨m,pos,h⟩ := ann i
    exact ⟨m,pos,coefficientAnnihilator_map Q h⟩)
    (fun h _ ↦ properBaseChange_of_curves properCurveBaseChange h)
    (fun h _ ↦ properBaseChange_of_curves properCurveBaseChange h) d).some
  let F := (extensionByZero C.j R).obj (T.obj a)
  let Γ := (sheafSections (pullback C.p s).smallEtaleTopology (ModuleCat.{0} R)).obj (op (baseObject _))
  let h := stalkToFibre C.p F s d
  have : (extensionByZero C.j R).Additive := (extensionByZeroAdjunction C.j).left_adjoint_additive
  obtain ⟨m,pos,kill⟩ := ann a
  have : IsIso h := stalkToFibre_isIso_of_stacks095T C.p s (properBaseChange_of_curves properCurveBaseChange C.p) F
    m pos (coefficientAnnihilator_map (extensionByZero C.j R) kill) d
  let e := (asIso h ≪≫ (Γ.rightDerived d).mapIso ((extensionByZeroArithmeticIso cart R).app (T.obj a))).toLinearEquiv
  exact ⟨e.toAddEquiv.trans ((geometricModuleDerivedSections _ d).addCommGroupIsoToAddEquiv.trans
    (cmp.app a).toLinearEquiv.toAddEquiv)⟩

end DimensionGrowth.RegularTernaryCentre
