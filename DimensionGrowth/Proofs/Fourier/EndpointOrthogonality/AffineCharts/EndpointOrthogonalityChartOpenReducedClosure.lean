/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityLocallyClosedParameterChart
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierConstructibleSchemeDomain

/-! The reduced closure of the geometric points of an open in a possibly
nonreduced chart, including components disjoint from the open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.EndpointOrthogonality
open FourierConstructibleCurve CurveMarkedIdeal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {m : ℕ} (D : Chart K m) (S : Set (Vec K m))
    (O : (Spec (.of (chartRing D))).Opens) (den : D.inequations = []) (pts : chartOpenPoints D O = S)

/-- A point in the open satisfies every original chart equation, so the
reduced closure of these points is a closed subscheme of the chart. -/
def chartOpenClosureMap : chartRing D →+* fourierComponentRing S := by
  apply chartLift D (Ideal.Quotient.mk (vanishingIdeal K S))
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro z hz
    rw [←pts] at hz
    obtain ⟨φ,hφ,_⟩ := hz
    exact ((chartMap_point_iff D z).mpr ⟨φ,hφ⟩).1 p hp
  · rw [den,List.prod_nil,map_one]
    exact isUnit_one

local notation "q" => chartOpenClosureMap D S O den pts

theorem chartOpenClosureMap_poly (p : Poly K m) :
    (q) (chartMap D p) = Ideal.Quotient.mk (vanishingIdeal K S) p :=
  chartLift_chartMap _ _ _ _ _

theorem chartOpenClosureMap_surjective : Function.Surjective (q) := by
  intro b
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨chartMap D p,chartOpenClosureMap_poly D S O den pts p⟩

private theorem evaluation_comp_chart (z : zeroLocus K (vanishingIdeal K S)) :
    ((evaluation S z).toRingHom.comp (q)).comp (chartMap D) = eval z.val :=
  RingHom.ext fun p ↦ (congrArg (evaluation S z) (chartOpenClosureMap_poly D S O den pts p)).trans
    (evaluation_mk S z p)

/-- Pullback of the specified open to the reduced closure is exactly
the original mask on its evaluation points. -/
theorem chartOpenClosure_point (z : zeroLocus K (vanishingIdeal K S)) :
    PrimeSpectrum.comap (q) (affinePoint S z) ∈ O ↔ z.val ∈ S := by
  let g := (evaluation S z).toRingHom.comp (q)
  have eg : g.comp (chartMap D) = eval z.val := evaluation_comp_chart D S O den pts z
  refine Iff.trans ?_ (Set.ext_iff.mp pts z.val)
  constructor
  · exact fun h ↦ ⟨g,eg,h⟩
  · rintro ⟨φ,hφ,hO⟩
    have e : φ = g := chartRing_hom_ext D (fun p ↦ DFunLike.congr_fun (hφ.trans eg.symm) p)
    exact (show chartKernelPoint g ∈ O from e ▸ hO)

/-- The closed immersion from the reduced closure contains the entire
open on the underlying prime spectrum, even when the chart has nilpotents. -/
theorem chartOpenClosure_contains [IsAlgClosed K] :
    O.1 ⊆ Set.range (PrimeSpectrum.comap (q)) := by
  letI : Algebra K (chartRing D) := ((chartMap D).comp MvPolynomial.C).toAlgebra
  have ft : ((chartMap D).comp MvPolynomial.C).FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (chartParameter_locallyOfFiniteType D)
  have : Algebra.FiniteType K (chartRing D) := RingHom.finiteType_algebraMap.mp ft
  let W : Set (PrimeSpectrum (chartRing D)) := O.1 \ Set.range (PrimeSpectrum.comap (q))
  have ow : IsOpen W := O.isOpen.sdiff
    (PrimeSpectrum.isClosed_range_comap_of_surjective _ _ (chartOpenClosureMap_surjective D S O den pts))
  have cw : IsConstructible W := (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible ow
  intro p hp
  by_contra off
  obtain ⟨a,ha,_⟩ := (parameterPoint_mem_comap_image_iff (Algebra.ofId K (chartRing D)) W cw
    (AlgHom.id K K)).mp ⟨p,⟨hp,off⟩,Subsingleton.elim _ _⟩
  let z : Vec K m := fun i ↦ a (chartMap D (X i))
  have evalEq : a.toRingHom.comp (chartMap D) = eval z := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (a.commutes r).trans (eval_C _).symm
    · intro i
      exact (eval_X (f := z) i).symm
  have hz : z ∈ S := pts ▸ (show z ∈ chartOpenPoints D O from ⟨a.toRingHom,evalEq,ha.1⟩)
  let z' : zeroLocus K (vanishingIdeal K S) := ⟨z,zeroLocus_vanishingIdeal_le S hz⟩
  have eq : (evaluation S z').toRingHom.comp (q) = a.toRingHom := chartRing_hom_ext D
    (fun p ↦ DFunLike.congr_fun ((evaluation_comp_chart D S O den pts z').trans evalEq.symm) p)
  exact ha.2 ⟨affinePoint S z',congrArg chartKernelPoint eq⟩

end DimensionGrowth.EndpointOrthogonality
