/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalitySchematicPivotBoundary
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterOpenCut

/-! Computing a masked compact coefficient on a closed subscheme whose
underlying space contains its open support, with arbitrary nilpotents. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V X Z : Scheme.{0}} (i : Z ⟶ V) [IsClosedImmersion i]
    (j : V ⟶ X) [IsOpenImmersion j] [QuasiCompact (i ≫ j)] (O : V.Opens)
    (inside : O.1 ⊆ Set.range i) {J : Type} [SmallCategory J] {R : Type} [CommRing R]
    (T : J ⥤ ModSheaf V R)
local notation "h" => i ≫ j
local notation "e" => (h).imageι
local notation "u" => (h).toImage
local notation "pb" g:arg => arithmeticPullback g (ModuleCat.{0} R)
local notation "ex" g:arg => extensionByZero g R
local notation "cut" => parameterOpenCut O R

/-- Whole compact cohomology diagrams agree after passage to the supported
closed subscheme and its scheme-theoretic closure in the given model. -/
@[no_expose] def supportedOpenCompactModules (d : ℕ) :
    (T ⋙ cut) ⋙ fourierCompactModuleFunctor j R d ≅
      ((T ⋙ pb i) ⋙ parameterOpenCut (i ⁻¹ᵁ O) R) ⋙ fourierCompactModuleFunctor (u) R d := by
  let F := T ⋙ cut
  let G := F ⋙ ex j
  let H := fourierModuleCohomologyFunctor X R d
  let sq := interiorClosed_schematicImageSquare i j
  have off (a : J) (x : X) (hx : x ∉ Set.range (e)) :
      IsZero ((geometricStalks X R x).obj (G.obj a)) := by
    have out : x ∉ Set.range (O.ι ≫ j) := by
      rintro ⟨v,rfl⟩
      obtain ⟨z,hz⟩ := inside v.2
      exact hx ⟨(u) z,(congrArg (fun g : Z ⟶ X ↦ g z) (h).toImage_imageι).trans (congrArg j hz)⟩
    let F₀ := (pb O.ι).obj (T.obj a)
    exact (extensionByZero_boundary (O.ι ≫ j) F₀ x out).of_iso
      ((geometricStalks X R x).mapIso ((compactOpenExtensionComp O.ι j R).app F₀))
  let b := orderedClosedDirectImage G [] (e) (by simp) (fun a x hx ↦ Or.inr (off a x hx))
  let cmp : G ≅ ((F ⋙ pb i) ⋙ ex (u)) ⋙ push (e) R :=
    b ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft F (extensionByZeroArithmeticIso sq R)) _
  exact Functor.isoWhiskerRight cmp H ≪≫
    Functor.isoWhiskerLeft ((F ⋙ pb i) ⋙ ex (u)) (finiteImageModuleCohomology (e) R d) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft T (pullbackParameterOpenCut i O R))
      (fourierCompactModuleFunctor (u) R d)

end DimensionGrowth.EndpointOrthogonality
