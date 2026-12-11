/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineUnitExcision
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotPrefixes

/-! Excision of all first-unit strata for the actual affine coefficient tower
on any proper model of the original affine chart, including repeated pivots. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
    (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)]
    (C : TauCeti.Compactification (affineChartStructuralMap D f))
    (curves : ProperBaseChangeOverAlgClosed.{0,0}) (odd : ringChar k ≠ 2)
local notation "Λ" => Integral k
local notation "slopes" => E.freeCoefficientPolynomial h l
local notation "opens" => (List.ofFn (slopes)).map (affinePivotOpen D f)
local notation "T" => fourierIntegralLevelDiagram (k := k) (MvPolynomial.map (chartMap D) (E.freeVariablePolynomial h l))
local notation "cZ" => affineIncidenceInclusion D (slopes)

include curves odd in
/-- On the single proper model, each open in the prescribed order satisfies
the integral fixed-action condition on the actual localization sequence. -/
theorem affineModel_orderedFixed (d : ℕ) : orderedOpenFixed d ((opens).map (fun O ↦ C.j ''ᵁ O))
    ((T) ⋙ extensionByZero C.j (Λ)) := by
  rw [List.map_map]
  apply orderedFixedOfPrefixes
  intro before p after eq b s m _
  obtain ⟨i,hi,hb⟩ := ofFn_pivotPrefix (slopes) before p after eq
  subst p
  subst before
  rw [← List.map_map]
  intro x
  have fixed := E.affineUnitOpen_fixed h l D i C curves odd b.unop m s
  exact ConcreteCategory.congr_hom fixed x

/-- On a nonempty affine parameter chart with arbitrary free coordinates,
the original compact integral limit after nontrivial character specialization
is the compact integral limit of the restricted coefficients on the incidence
chart. The only external hypothesis is the proper-curve input of Tag 0A59. -/
@[no_expose] def affineChart_characterExcision (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit ((T) ⋙ fourierCompactModuleFunctor C.j (Λ) d)) ≅
    (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit (((T) ⋙ arithmeticPullback (cZ) (ModuleCat.{0} (Λ))) ⋙
      fourierCompactModuleFunctor ((cZ) ≫ C.j).toImage (Λ) d)) := by
  have locus (x : affineFreeChart D f) : x ∈ Set.range (cZ) ↔ ∀ O ∈ (opens), x ∉ O := by
    rw [affineIncidence_locus]
    constructor
    · intro all O mem
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      exact all i
    · intro all i
      exact all _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
  exact schematicPivotExcision (cZ) C.j (opens) locus (T) d (E.affineModel_orderedFixed h l D C curves odd d) ι ψ nt

end DimensionGrowth.Endpoint
