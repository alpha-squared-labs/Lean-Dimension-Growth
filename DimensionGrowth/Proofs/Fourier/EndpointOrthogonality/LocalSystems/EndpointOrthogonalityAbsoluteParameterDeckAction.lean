/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityAbsoluteParameterGraph
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleIntegralDeckAction

/-! The actual absolute compact module over a parameter mask with trivial
relative deck action, on an independently prescribed proper model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private theorem mapFixedUnderIso {A B : Type*} [Category* A] [Category* B]
    {P Q : A ⥤ B} (e : P ≅ Q) {X : A} (h : X ⟶ X) (fixed : Q.map h = 𝟙 _) : P.map h = 𝟙 _ := by
  apply (cancel_mono (e.hom.app X)).mp
  rw [e.hom.naturality,fixed,Category.comp_id,Category.id_comp]

variable {K : Type} [Field K] [IsAlgClosed K] {U B : Scheme.{0}} (f : U ⟶ B) (g : B ⟶ Spec (.of K))
    (C : TauCeti.Compactification f) (D : TauCeti.Compactification g) (M : TauCeti.Compactification (f ≫ g))
    {R : Type} [CommRing R] {J : Type*} [Category* J] (F : J ⥤ ModSheaf U R)
    (ann : ∀ z, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj z) = 0) (curves : ProperBaseChangeOverAlgClosed.{0,0})

include D ann curves in
/-- Trivial deck scalars on all relative compact higher images fix the
actual absolute compact groups at every degree and coefficient index. -/
theorem absoluteParameterDeckFixed {G : Type} [AddCommGroup G] [Fintype G] (χ : AddChar G R)
    (unit : IsUnit (Fintype.card G : R))
    (fixed : ∀ (z : J) (d : ℕ) (a : G), χ a • 𝟙 ((chartCompactHigherImage C R d).obj (F.obj z)) = 𝟙 _)
    (z : J) (d : ℕ) (a : G) : χ a • 𝟙 ((fourierCompactModuleFunctor M.j R d).obj (F.obj z)) = 𝟙 _ := by
  obtain ⟨V,cmp⟩ := parameterGraphHigher f g C D M F ann curves
  let N := absoluteParameterModel f g D V
  let Z := F.obj z
  let E := extensionByZero D.j R
  have fix (b : ℕ) (s : G) : χ s • 𝟙 ((chartCompactHigherImage V R b).obj Z) = 𝟙 _ := by
    have h := congrArg E.map (fixed z b s)
    rw [extensionByZero_smul_identity,E.map_id] at h
    exact fixedScalarUnderIso ((cmp b).some.app z).symm _ h
  let u := χ a • 𝟙 Z
  let P := (push D.p R).rightDerivedFunctorPlus
  have inner := compactImage_deck_fixed V Z χ unit fix a
  let lift : chartCompactImage N R ≅ chartCompactImage V R ⋙ P :=
    Functor.isoWhiskerLeft (extensionByZero V.j R ⋙ DerivedCategory.Plus.singleFunctor (ModSheaf V.Xbar R) 0)
      (compactParameterDerivedComp V.p D.p R)
  have whole : (chartCompactImage N R).map u = 𝟙 _ :=
    mapFixedUnderIso lift u (by change P.map ((chartCompactImage V R).map u) = _; rw [inner,P.map_id]; rfl)
  let H := DerivedCategory.Plus.homologyFunctor (ModSheaf (Spec (.of K)) R) d
  let e : chartCompactImage N R ⋙ H ≅ chartCompactHigherImage N R d :=
    Functor.isoWhiskerLeft (extensionByZero N.j R) (Stacks.DerivedIndexing.rightDerivedIso (push N.p R) d).symm
  have higher : (chartCompactHigherImage N R d).map u = 𝟙 _ :=
    mapFixedUnderIso e.symm u (by change H.map ((chartCompactImage N R).map u) = _; rw [whole,H.map_id]; rfl)
  let Φ := (Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber (A := ModuleCat.{0} R)
  have group := mapFixedUnderIso (compactModulePoint N R d) u (by
    change Φ.map ((chartCompactHigherImage N R d).map u) = _
    rw [higher,Φ.map_id]; rfl)
  let model := (compactModels_of_baseChange N M F ann (fun p _ ↦ properBaseChange_of_curves curves p)
    (fun p _ ↦ properBaseChange_of_curves curves p) d).some
  apply fixedScalarUnderIso (L := R) (model.app z) (χ a)
  change (fourierModuleCohomologyFunctor _ R d).map ((extensionByZero N.j R).map (χ a • 𝟙 Z)) = _ at group
  rw [extensionByZero_smul_identity] at group
  exact group

end DimensionGrowth.EndpointOrthogonality
