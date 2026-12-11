/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactRefinementTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityDerivedCompactImageLift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactTowerSpecialization

/-! Changing a compactification by a proper modification covered by two
relative affine opens preserves the original compact module diagram and its
character specialization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k R : Type} [Field k] [CommRing R] {U X Y : Scheme.{0}}
  (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [QuasiCompact i] [IsOpenImmersion j] [QuasiCompact j]
  (p : X ⟶ Y) [IsProper p] (sq : IsPullback (𝟙 U) i j p)
  (q : Y ⟶ Spec (.of k)) [IsProper q]
  {J : Type*} [Category* J] (T : J ⥤ ModSheaf U R)
  (V W : X.Opens) [IsAffineHom (V.ι ≫ p)] [IsAffineHom (W.ι ≫ p)] (cover : V ⊔ W = ⊤)
  (ann : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj t) = 0)

local notation "Ci" => TauCeti.Compactification.ofHom i (p ≫ q) ((Category.assoc i p q).symm.trans (congrArg (fun (a : U ⟶ Y) ↦ a ≫ q) (sq.w.symm.trans (Category.id_comp j))))
local notation "Cj" => TauCeti.Compactification.ofHom j q rfl

/-- Two-chart proper modification of the compactification, now over the
field and before taking absolute cohomology. -/
@[no_expose] def twoChartCompactImage :
    T ⋙ chartCompactImage (Ci) R ≅ T ⋙ chartCompactImage (Cj) R := by
  let Q := (push q R).rightDerivedFunctorPlus
  let D := (T ⋙ extensionByZero i R) ⋙ DerivedCategory.Plus.singleFunctor (ModSheaf X R) 0
  let a := Functor.isoWhiskerLeft D (compactParameterDerivedComp p q R)
  let b := Functor.isoWhiskerRight (twoChartRefinementTower i j p sq R T V W cover ann) Q
  exact a ≪≫ b

/-- The two genuine small compact module diagrams are isomorphic in
every degree, naturally for all maps of the chosen coefficient tower. -/
@[no_expose] def twoChartCompactModules (n : ℕ) :
    T ⋙ fourierCompactModuleFunctor i R n ≅ T ⋙ fourierCompactModuleFunctor j R n := by
  let a := Functor.isoWhiskerLeft T (compactImageCoefficientLift (Ci) R)
  let b := Functor.isoWhiskerRight (twoChartCompactImage i j p sq q T V W cover ann)
    (derivedModuleLift R (Spec (.of k)))
  let c := Functor.isoWhiskerLeft T (compactImageCoefficientLift (Cj) R)
  let H := etaleModuleDerivedGlobalSections.{0,0} R (Spec (.of k)) ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) (n : ℤ)
  let e := Functor.isoWhiskerRight (a ≪≫ b ≪≫ c.symm) H
  exact compactTowerOfDerived (stacksCompactification (Ci)) (stacksCompactification (Cj)) T T n n e

/-- The inverse limits and their scalar specializations agree. -/
@[no_expose] def twoChartCompactSpecialization [HasLimitsOfShape J (ModuleCat.{0} R)]
    {K : Type} [CommRing K] (χ : R →+* K) (n : ℕ) :
    (ModuleCat.extendScalars.{0,0,0} χ).obj (limit (T ⋙ fourierCompactModuleFunctor i R n)) ≅
      (ModuleCat.extendScalars.{0,0,0} χ).obj (limit (T ⋙ fourierCompactModuleFunctor j R n)) :=
  (ModuleCat.extendScalars χ).mapIso (lim.mapIso (twoChartCompactModules i j p sq q T V W cover ann n))

end DimensionGrowth.EndpointOrthogonality
