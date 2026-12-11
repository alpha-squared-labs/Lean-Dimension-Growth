/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCurveBaseChange
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactDiagramConcentration

/-! Comparison of two relative compactifications over an arbitrary parameter
scheme, natural in a diagram of sheaves of levelwise bounded exponent. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {U B : Scheme.{0}} {f : U ⟶ B} (C D : TauCeti.Compactification f)
    {R : Type} [CommRing R] {J : Type*} [Category* J] (T : J ⥤ ModSheaf U R)
    (ann : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj t) = 0)

private def chartHigherFromDerived (C : TauCeti.Compactification f) (R : Type) [CommRing R] (d : ℕ) :
    chartCompactImage C R ⋙ DerivedCategory.Plus.homologyFunctor (ModSheaf B R) d ≅ chartCompactHigherImage C R d :=
  Functor.isoWhiskerLeft (extensionByZero C.j R) (Stacks.DerivedIndexing.rightDerivedIso (push C.p R) d).symm

private def refinementImage {V : Scheme.{0}} (i : U ⟶ V) [IsOpenImmersion i] [QuasiCompact i]
    (h : V ⟶ C.Xbar) [IsProper h] (w : i ≫ h = C.j) [IsDominant i]
    (bc : CohomologyCommutesWithBaseChange.{0,0} h) :
    ((T ⋙ extensionByZero i R) ⋙ relativeImage (h ≫ C.p) R) ≅ T ⋙ chartCompactImage C R := by
  let A := (T ⋙ extensionByZero i R) ⋙ DerivedCategory.Plus.singleFunctor (ModSheaf V R) 0
  let e := properRefinementTower_of_baseChange i C.j h (sharedOpen_isPullback i C.j h w) bc T ann
  exact Functor.isoWhiskerLeft A (compactParameterDerivedComp h C.p R) ≪≫
    Functor.isoWhiskerRight e ((push C.p R).rightDerivedFunctorPlus)

/-- Closing the common graph over the parameter scheme identifies the
two relative derived compact images under proper base change. -/
@[no_expose] def relativeCompactModels (curves : ProperBaseChangeOverAlgClosed.{0,0}) :
    T ⋙ chartCompactImage C R ≅ T ⋙ chartCompactImage D R := by
  let v := pullback.lift C.j D.j (C.obj.ι_π.trans D.obj.ι_π.symm)
  let l := pullback.fst C.p D.p
  let r := pullback.snd C.p D.p
  have hl : v ≫ l = C.j := pullback.lift_fst ..
  have hr : v ≫ r = D.j := pullback.lift_snd ..
  have : IsImmersion (v ≫ l) := hl ▸ inferInstanceAs (IsImmersion C.j)
  have : IsImmersion v := IsImmersion.of_comp v l
  have : QuasiCompact (v ≫ l) := hl ▸ inferInstanceAs (QuasiCompact C.j)
  have : QuasiCompact v := QuasiCompact.of_comp v l
  let a := v.imageι ≫ l
  let b := v.imageι ≫ r
  have wa : v.toImage ≫ a = C.j := by rw [show a = _ from rfl,← Category.assoc,v.toImage_imageι,hl]
  have wb : v.toImage ≫ b = D.j := by rw [show b = _ from rfl,← Category.assoc,v.toImage_imageι,hr]
  have eq : a ≫ C.p = b ≫ D.p := by
    dsimp only [a,b,l,r]
    rw [Category.assoc,pullback.condition,← Category.assoc]
  let e := refinementImage C T ann v.toImage a wa (properBaseChange_of_curves curves a)
  let e' := refinementImage D T ann v.toImage b wb (properBaseChange_of_curves curves b)
  exact e.symm ≪≫ eqToIso (congrArg (fun g ↦ (T ⋙ extensionByZero v.toImage R) ⋙ relativeImage g R) eq) ≪≫ e'

/-- Every classical higher image and every map of the torsion coefficient
diagram are preserved by changing the relative compactification. -/
@[no_expose] def relativeCompactModelsHigher (curves : ProperBaseChangeOverAlgClosed.{0,0}) (d : ℕ) :
    T ⋙ chartCompactHigherImage C R d ≅ T ⋙ chartCompactHigherImage D R d :=
  Functor.isoWhiskerLeft T (chartHigherFromDerived C R d).symm ≪≫
    Functor.isoWhiskerRight (relativeCompactModels C D T ann curves)
      (DerivedCategory.Plus.homologyFunctor (ModSheaf B R) d) ≪≫
    Functor.isoWhiskerLeft T (chartHigherFromDerived D R d)

end DimensionGrowth.EndpointOrthogonality
