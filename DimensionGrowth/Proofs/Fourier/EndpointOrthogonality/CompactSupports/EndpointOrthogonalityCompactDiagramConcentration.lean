/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactDerivedConcentration
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartCompactLine
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHom
public import StacksFrontier.Homology.DerivedIndexing.Basic

/-! A compact image concentrated in one degree throughout a coefficient
diagram is naturally isomorphic to the diagram of its surviving sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange EtaleLinearHom
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A diagram concentrated in one degree is naturally determined by its cohomology diagram there. -/
@[no_expose] def singleDiagramIso {J A : Type*} [Category* J] [Category* A] [Abelian A] [HasDerivedCategory A]
    (T : J ⥤ DerivedCategory.Plus A) (n : ℤ) (G : J ⥤ A)
    (h : ∀ j, Nonempty (T.obj j ≅ (DerivedCategory.Plus.singleFunctor A n).obj (G.obj j)))
    (e : T ⋙ DerivedCategory.Plus.homologyFunctor A n ≅ G) :
    T ≅ G ⋙ DerivedCategory.Plus.singleFunctor A n := by
  let U := T ⋙ DerivedCategory.Plus.ι
  let S := DerivedCategory.singleFunctor A n
  let H := DerivedCategory.homologyFunctor A n
  have img (j : J) : S.essImage (U.obj j) :=
    ⟨G.obj j, ⟨((DerivedCategory.Plus.singleFunctorιIso A n).app _).symm ≪≫
      DerivedCategory.Plus.ι.mapIso (h j).some.symm⟩⟩
  let K := Functor.essImage.liftFunctor U S img
  let a : K ⋙ S ≅ U := Functor.essImage.liftFunctorCompIso U S img
  let b : K ≅ K ⋙ S ⋙ H := (Functor.rightUnitor K).symm ≪≫
    Functor.isoWhiskerLeft K (DerivedCategory.singleFunctorCompHomologyFunctorIso A n).symm
  let c : K ≅ G := b ≪≫ (Functor.associator K S H).symm ≪≫ Functor.isoWhiskerRight a H ≪≫ e
  apply Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
  exact a.symm ≪≫ Functor.isoWhiskerRight c S ≪≫
    Functor.isoWhiskerLeft G (DerivedCategory.Plus.singleFunctorιIso A n).symm ≪≫
    (Functor.associator G _ _).symm

variable {X B : Scheme.{0}} {p : X ⟶ B} (C : TauCeti.Compactification p) (Λ : Type) [CommRing Λ]
attribute [local instance] HasDerivedCategory.standard

/-- Concentration of the entire compact image, including its maps, from the
actual diagram of classical higher direct images for the chosen compactification. -/
@[no_expose] def compactDiagram_single {J : Type*} [Category* J] (T : J ⥤ ModSheaf X Λ)
    (n : ℕ) (G : J ⥤ ModSheaf B Λ) (top : T ⋙ chartCompactHigherImage C Λ n ≅ G)
    (off : ∀ d : ℕ, d ≠ n → IsZero (T ⋙ chartCompactHigherImage C Λ d)) :
    T ⋙ chartCompactImage C Λ ≅ G ⋙ DerivedCategory.Plus.singleFunctor (ModSheaf B Λ) n := by
  let F := push C.p Λ
  apply singleDiagramIso
  · intro j
    exact ⟨boundedRightDerived_single F ((extensionByZero C.j Λ).obj (T.obj j)) n
      (top.app j) (fun d hd ↦ (T ⋙ chartCompactHigherImage C Λ d).isZero_iff.mp (off d hd) j)⟩
  · let u : chartCompactImage C Λ ⋙ DerivedCategory.Plus.homologyFunctor (ModSheaf B Λ) n ≅
        chartCompactHigherImage C Λ n :=
      Functor.isoWhiskerLeft (extensionByZero C.j Λ) (Stacks.DerivedIndexing.rightDerivedIso F n).symm
    exact Functor.associator T _ _ ≪≫ Functor.isoWhiskerLeft T u ≪≫ top

end DimensionGrowth.EndpointOrthogonality
