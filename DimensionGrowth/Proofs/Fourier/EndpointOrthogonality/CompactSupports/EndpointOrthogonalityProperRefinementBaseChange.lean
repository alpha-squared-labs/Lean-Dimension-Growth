/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactRefinementGroups
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzStacksProperBaseChangeFibre

/-! A proper refinement of an étale compactification preserves the coefficient
diagram whenever its torsion cohomology commutes with base change (Tag 095T).
Only geometric fibres of extensions by zero enter the proof. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X Y : Scheme.{0}} (i : U ⟶ X) (j : U ⟶ Y)
  [IsOpenImmersion i] [QuasiCompact i] [IsOpenImmersion j]
  (p : X ⟶ Y) [IsProper p] (sq : IsPullback (𝟙 U) i j p)
  (bc : CohomologyCommutesWithBaseChange.{0,0} p) {R : Type} [CommRing R]
local notation "E" v:arg => extensionByZero v R
local notation "C" => TauCeti.Compactification.ofHom i p (sq.w.symm.trans (Category.id_comp j))

include sq bc in
omit [QuasiCompact i] [IsProper p] in
/-- For a proper-square comparison at torsion coefficients, every positive
direct image of the extension by zero vanishes on the shared open and its boundary. -/
theorem sharedOpen_higherZero_of_baseChange (F : ModSheaf U R) (m : ℕ) (pos : 0 < m)
    (ann : m • 𝟙 F = 0) (n : ℕ) :
    IsZero (((push p R).rightDerived (n+1)).obj ((E i).obj F)) := by
  have : (E i).IsLeftAdjoint := (extensionByZeroAdjunction i).isLeftAdjoint
  have : PreservesBinaryBiproducts (E i) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (E i).Additive := Functor.additive_of_preservesBinaryBiproducts _
  apply geometricStalks_conservative.isZero_iff.mpr
  intro y
  let s := geometricPoint y
  let v := stalkToFibre p ((E i).obj F) s (n+1)
  have : IsIso v := stalkToFibre_isIso_of_stacks095T p s bc _ m pos (coefficientAnnihilator_map (E i) ann) _
  let G := (arithmeticPullback (pullback.fst p s) (ModuleCat.{0} R)).obj ((E i).obj F)
  let e := (asIso v).toLinearEquiv.toAddEquiv.trans
    (geometricModuleDerivedSections G (n+1)).addCommGroupIsoToAddEquiv
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (e.toEquiv.subsingleton_congr.mpr (fourierSharedOpenGeometricFibre_acyclic i j p sq F s n))

variable {J : Type*} [Category* J] (T : J ⥤ ModSheaf U R)
  (ann : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj t) = 0)

include bc ann in
/-- Comparison of the entire relative derived image on a proper refinement. -/
@[no_expose] def properRefinementTower_of_baseChange :
    T ⋙ chartCompactImage (C) R ≅ (T ⋙ (E j)) ⋙ DerivedCategory.Plus.singleFunctor (ModSheaf Y R) 0 := by
  apply compactDiagram_single (C) R T 0 (T ⋙ (E j))
  · exact Functor.isoWhiskerLeft T (sharedOpenZero i j p sq R)
  · intro q h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    apply (Functor.isZero_iff _).mpr
    intro t
    obtain ⟨m,pos,kill⟩ := ann t
    exact sharedOpen_higherZero_of_baseChange i j p sq bc (T.obj t) m pos kill n

variable {K : Type} [Field K] (q : Y ⟶ Spec (.of K)) [IsProper q] [QuasiCompact j]
local notation "Ci" => TauCeti.Compactification.ofHom i (p ≫ q) ((Category.assoc i p q).symm.trans (congrArg (fun (a : U ⟶ Y) ↦ a ≫ q) (sq.w.symm.trans (Category.id_comp j))))
local notation "Cj" => TauCeti.Compactification.ofHom j q rfl

include sq bc ann in
/-- Comparison of the original compact modules in every degree, natural in
the precision diagram, before any inverse limit or scalar extension. -/
@[no_expose] def properRefinementModules_of_baseChange (n : ℕ) :
    T ⋙ fourierCompactModuleFunctor i R n ≅ T ⋙ fourierCompactModuleFunctor j R n := by
  let Q := (push q R).rightDerivedFunctorPlus
  let D := (T ⋙ (E i)) ⋙ DerivedCategory.Plus.singleFunctor (ModSheaf X R) 0
  let a := Functor.isoWhiskerLeft D (compactParameterDerivedComp p q R)
  let b := Functor.isoWhiskerRight (properRefinementTower_of_baseChange i j p sq bc T ann) Q
  let e : T ⋙ chartCompactImage (Ci) R ≅ T ⋙ chartCompactImage (Cj) R := a ≪≫ b
  let l := Functor.isoWhiskerLeft T (compactImageCoefficientLift (Ci) R)
  let r := Functor.isoWhiskerLeft T (compactImageCoefficientLift (Cj) R)
  let H := etaleModuleDerivedGlobalSections.{0,0} R (Spec (.of K)) ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) (n : ℤ)
  let c := Functor.isoWhiskerRight (l ≪≫ Functor.isoWhiskerRight e (derivedModuleLift R _) ≪≫ r.symm) H
  exact compactTowerOfDerived (stacksCompactification (Ci)) (stacksCompactification (Cj)) T T n n c

end DimensionGrowth.EndpointOrthogonality
