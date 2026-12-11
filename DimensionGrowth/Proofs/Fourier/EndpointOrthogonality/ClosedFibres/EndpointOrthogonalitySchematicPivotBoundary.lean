/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOrderedClosedSupport
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteDirectImageModules
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison

/-! Identify the actual closed quotient of a compactified coefficient diagram
with the restriction to the interior closed locus in its schematic closure. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleBaseChange EtaleCompactSections
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V X Z : Scheme.{0}} (i : Z ⟶ V) [IsClosedImmersion i]
    (j : V ⟶ X) [IsOpenImmersion j] [QuasiCompact (i ≫ j)] (us : List V.Opens)
    (locus : ∀ v : V, v ∈ Set.range i ↔ ∀ O ∈ us, v ∉ O)
    {J : Type} [SmallCategory J] {R : Type} [CommRing R] (F : J ⥤ ModSheaf V R)
local notation "vs" => us.map (fun O ↦ j ''ᵁ O)
local notation "h" => i ≫ j
local notation "e" => (h).imageι
local notation "t" => (h).toImage
local notation "E" f:arg => extensionByZero f R
local notation "pb" f:arg => arithmeticPullback f (ModuleCat.{0} R)

/-- The complement may carry any closed subscheme structure with the indicated
support. The isomorphism is natural in all coefficient and transition maps. -/
@[no_expose] def schematicPivotBoundary :
    orderedBoundaryDiagram (vs) (F ⋙ E j) ≅ ((F ⋙ pb i) ⋙ E (t)) ⋙ push (e) R := by
  have sq := interiorClosed_schematicImageSquare i j
  have disjoint (w : (h).image) (O : X.Opens) (mem : O ∈ (vs)) : (e) w ∉ O := by
    obtain ⟨A,ha,rfl⟩ := List.mem_map.mp mem
    rintro ⟨v,hv,fac⟩
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback sq v w fac
    exact (locus v).mp ⟨z,hz⟩ A ha hv
  have support (a : J) (x : X) (outside : x ∉ Set.range (e)) :
      (∃ O ∈ (vs), x ∈ O) ∨ IsZero ((geometricStalks X R x).obj ((E j).obj (F.obj a))) := by
    by_cases inside : x ∈ Set.range j
    · obtain ⟨v,rfl⟩ := inside
      by_contra! failure
      have avoids (O : V.Opens) (mem : O ∈ us) : v ∉ O := fun hv ↦
        failure.1 (j ''ᵁ O) (List.mem_map.mpr ⟨O,mem,rfl⟩) ⟨v,hv,rfl⟩
      obtain ⟨z,hz⟩ := (locus v).mpr avoids
      exact outside ⟨(t) z,(congrArg (fun m : Z ⟶ X ↦ m z) (h).toImage_imageι).trans (congrArg j hz)⟩
    · exact Or.inr (extensionByZero_boundary j (F.obj a) x inside)
  exact orderedClosedDirectImage (F ⋙ E j) (vs) (e) disjoint support ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft F (extensionByZeroArithmeticIso sq R)) (push (e) R)

/-- The compact cohomology groups of the closed part, over the original
coefficient ring, commute with every map in the coefficient diagram. -/
@[no_expose] def schematicPivotBoundaryCohomology (d : ℕ) :
    orderedBoundaryDiagram (vs) (F ⋙ E j) ⋙ fourierModuleCohomologyFunctor X R d ≅
      (F ⋙ pb i) ⋙ fourierCompactModuleFunctor (t) R d :=
  Functor.isoWhiskerRight (schematicPivotBoundary i j us locus F) _ ≪≫
    Functor.isoWhiskerLeft ((F ⋙ pb i) ⋙ E (t)) (finiteImageModuleCohomology (e) R d)

variable {k : Type} [Field k] [Fintype k]
local notation "Λ" => Integral k

/-- Under the adjacent fixed-action condition the original specialized limit
is the compact group on the closed locus in its induced compactification. -/
@[no_expose] def schematicPivotExcision (T : J ⥤ ModSheaf V (Λ)) (d : ℕ)
    (fixed : orderedOpenFixed d (vs) (T ⋙ extensionByZero j (Λ)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit (T ⋙ fourierCompactModuleFunctor j (Λ) d)) ≅
    (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit ((T ⋙ arithmeticPullback i (ModuleCat.{0} (Λ))) ⋙ fourierCompactModuleFunctor (t) (Λ) d)) := by
  let χ := ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)
  let H := fourierModuleCohomologyFunctor X (Λ) d
  let G := T ⋙ extensionByZero j (Λ)
  have := orderedOpenExcision (vs) G d fixed ι ψ nt
  exact asIso (χ.map (lim.map (Functor.whiskerRight (orderedBoundaryMap (vs) G) H))) ≪≫
    χ.mapIso (lim.mapIso (schematicPivotBoundaryCohomology i j us locus T d))

end DimensionGrowth.EndpointOrthogonality
