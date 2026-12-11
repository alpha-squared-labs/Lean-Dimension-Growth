/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterBoundaryProjection

/-! Projection formula for any parameter cut on a compact torsion diagram.
The same tree is used upstairs and downstairs, including its closed leaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ZeroObject
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (C : TauCeti.Compactification f) (R : Type) [CommRing R]
  {J : Type*} [Category* J] (T : J ⥤ ModSheaf X R) (ann : ∀ j, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj j)=0)
local notation "Sh" X:arg => ModSheaf X R
local notation "H" d:arg => chartCompactHigherImage C R d
local notation "part" U:arg => etaleModuleOpenRestriction (Scheme.Opens.ι U) R ⋙ extensionByZero (Scheme.Opens.ι U) R

private def openCutPair (O : Y.Opens) :
    (part O) ≅ parameterOpenCut O R :=
  Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (ModuleCat.{0} R) O.ι).symm _

private def higherPair {L P : (Sh X) ⥤ (Sh X)} {A B : (Sh Y) ⥤ (Sh Y)} (F : (Sh X) ⥤ (Sh Y)) [F.Additive]
    (a : (T ⋙ L) ⋙ F ≅ (T ⋙ F) ⋙ A)
    (b : (T ⋙ P) ⋙ F ≅ (T ⋙ F) ⋙ B) :
    (T ⋙ constructiblePairFunctor L P) ⋙ F ≅ (T ⋙ F) ⋙ constructiblePairFunctor A B := by
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  refine NatIso.ofComponents (fun j ↦ F.mapBiprod _ _ ≪≫ biprod.mapIso (a.app j) (b.app j)) ?_
  intro x y h
  have ha := a.hom.naturality h
  have hb := b.hom.naturality h
  dsimp only [Functor.comp_map] at ha hb
  apply biprod.hom_ext
  · simp [constructiblePairFunctor,Category.assoc]
    rw [←Category.assoc,←Functor.map_comp,biprod.map_fst,Functor.map_comp,Category.assoc,ha]
  · simp [constructiblePairFunctor,Category.assoc]
    rw [←Category.assoc,←Functor.map_comp,biprod.map_snd,Functor.map_comp,Category.assoc,hb]

include ann in
/-- Any compact higher direct image commutes with a given constructible
parameter tree, naturally for all arrows of a torsion coefficient diagram. -/
@[no_expose] def compactHigherParameterTree (S : OpenClosedCut Y) (d : ℕ) :
    (T ⋙ (S.pull f).selector R) ⋙ (H d) ≅ (T ⋙ (H d)) ⋙ S.selector R := by
  induction S with
  | retain => exact Iso.refl _
  | discard =>
    let Z := (0 : (Sh X) ⥤ (Sh X))
    let W := (0 : (Sh Y) ⥤ (Sh Y))
    have l (j : J) := (H d).map_isZero (((evaluation (Sh X) (Sh X)).obj (T.obj j)).map_isZero (isZero_zero _))
    have r (j : J) := ((evaluation (Sh Y) (Sh Y)).obj ((H d).obj (T.obj j))).map_isZero (isZero_zero _)
    exact NatIso.ofComponents (fun j ↦ (l j).iso (r j)) (fun {j i} h ↦ (l j).eq_of_src _ _)
  | branch O a b ha hb =>
    let D (S : OpenClosedCut Y) := T ⋙ (S.pull f).selector R
    have killed (S : OpenClosedCut Y) (j : J) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 ((D S).obj j)=0 := by
      obtain ⟨m,h,e⟩ := ann j
      exact ⟨m,h,coefficientAnnihilator_map ((S.pull f).selector R) e⟩
    let start := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (D a) (openCutPair R (f ⁻¹ᵁ O))) (H d)
    let middle := compactHigherOpenCut f O R (D a) (killed a) C properCurveBaseChange d
    let finish := Functor.isoWhiskerLeft ((D a) ⋙ (H d)) (openCutPair R O).symm
    let left := start ≪≫ middle ≪≫ finish ≪≫ Functor.isoWhiskerRight ha (part O)
    let right := compactHigherBoundaryCut f C R O (D b) (killed b) d ≪≫
      Functor.isoWhiskerRight hb (constructibleBoundaryFunctor (R:=R) O)
    exact higherPair R T (H d) left right

end DimensionGrowth.EndpointOrthogonality
