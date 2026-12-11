/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactTowerLeray
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierSharedOpenProperModel

/-! A proper modification with two relatively affine charts, identical
over the marked open, preserves the whole relative compact image tower. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange EtaleLinearHom

attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U X Y : Scheme.{0}} (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [QuasiCompact i] [IsOpenImmersion j]
  (p : X ⟶ Y) [IsProper p] (sq : IsPullback (𝟙 U) i j p) (Λ : Type) [CommRing Λ]
local notation "C" => TauCeti.Compactification.ofHom i p (sq.w.symm.trans (Category.id_comp j))
local notation "E" u:arg => extensionByZero u Λ
local notation "P" => push p Λ
local notation "Sg" => DerivedCategory.Plus.singleFunctor (ModSheaf Y Λ) 0

@[no_expose] def sharedOpenZero :
    chartCompactHigherImage (C) Λ 0 ≅ (E j) := by
  let a := Functor.sheafPushforwardContinuousId' (thickeningSiteId U) (ModuleCat.{0} Λ) U.smallEtaleTopology
  exact Functor.isoWhiskerLeft (E i) (P).rightDerivedZeroIsoSelf ≪≫
    (properDirectImageExtensionByZero (R := Λ) sq).symm ≪≫
    Functor.isoWhiskerRight a (E j) ≪≫ Functor.leftUnitor _

variable {J : Type*} [Category* J] (T : J ⥤ ModSheaf U Λ)
  (V W : X.Opens) [IsAffineHom (V.ι ≫ p)] [IsAffineHom (W.ι ≫ p)] (cover : V ⊔ W = ⊤)
  (ann : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj t) = 0)

/-- A refinement which is an isomorphism over the open introduces no new
cohomology along its boundary. The identification includes all coefficient maps. -/
@[no_expose] def twoChartRefinementTower :
    T ⋙ chartCompactImage (C) Λ ≅ (T ⋙ (E j)) ⋙ (Sg) := by
  apply compactDiagram_single (C) Λ T 0 (T ⋙ (E j))
  · exact Functor.isoWhiskerLeft T (sharedOpenZero i j p sq Λ)
  · intro q h
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    apply (Functor.isZero_iff _).mpr
    intro t
    obtain ⟨m, hm, kill⟩ := ann t
    have : NeZero m := ⟨hm.ne'⟩
    exact fourierSharedOpenProperHigher i j p sq (T.obj t) V W cover m kill q

/-- The higher direct images after any further parameter morphism agree
on the two models at every degree and precision. -/
@[no_expose] def twoChartRefinementHigher {Z : Scheme.{0}} (q : Y ⟶ Z) (d : ℕ) :
    T ⋙ (E i) ⋙ (push (p ≫ q) Λ).rightDerived d ≅
      (T ⋙ (E j)) ⋙ (push q Λ).rightDerived d := by
  simpa only [Nat.zero_add] using compactTower_compositeHigher (C) q Λ T (T ⋙ (E j)) 0
    (twoChartRefinementTower i j p sq Λ T V W cover ann) d

end DimensionGrowth.EndpointOrthogonality
