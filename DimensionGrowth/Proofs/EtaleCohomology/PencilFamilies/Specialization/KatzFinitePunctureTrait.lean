/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilGeometricBoundary
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzGeometricTraitFibre

/-! A point of the regular cover over the fraction field of the translated
power-series trait certifies étaleness at the finite puncture. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine ProjectivePencil
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

/-- An unramified parameter on a trait which factors through a smooth
curve generates the maximal ideal of the intermediate curve stalk. -/
theorem map_maximalIdeal_of_traitParameter {R : Type} [CommRing R] [IsLocalRing R]
    {X Y : Scheme.{0}} [IsIntegral X] (t : Spec (.of R) ⟶ X) (p : X ⟶ Y)
    [IsDiscreteValuationRing (X.presheaf.stalk (t (closedPoint R)))]
    (parameter : ∃ v, Irreducible ((Scheme.stalkClosedPointTo (t ≫ p)).hom v)) :
    (maximalIdeal (Y.presheaf.stalk (p (t (closedPoint R))))).map (p.stalkMap _).hom =
      maximalIdeal (X.presheaf.stalk (t (closedPoint R))) := by
  let α := (p.stalkMap (t (closedPoint R))).hom
  obtain ⟨v,hv⟩ := parameter
  rw [Scheme.stalkClosedPointTo_comp] at hv
  have irr : Irreducible (α v) := Irreducible.of_map (f := (Scheme.stalkClosedPointTo t).hom) hv
  apply le_antisymm (map_maximalIdeal_le α)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp irr]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_map_of_mem α (mem_nonunits_iff.mpr (fun unit ↦ irr.not_isUnit (unit.map α)))))

/-- A translated power-series trait sends the germ of T-a to its
uniformizer, also in the projective chart. -/
theorem translatedTrait_parameter {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (a : K) :
    let t := trait (k := K) (algebraMap K Ω a)
    ∃ v, Irreducible ((Scheme.stalkClosedPointTo (t ≫ parameterLineChart K)).hom v) := by
  let R := Polynomial K
  let t := trait (k := K) (algebraMap K Ω a)
  let y := t (closedPoint (PowerSeries Ω))
  let i := parameterLineChart K
  let g := (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.germ ⊤ y trivial
  have eq : g ≫ Scheme.stalkClosedPointTo t = CommRingCat.ofHom (traitMap (k := K) (algebraMap K Ω a)) := by
    rw [Category.assoc, Scheme.germ_stalkClosedPointTo_Spec, Iso.inv_hom_id_assoc]
  let b : R := Polynomial.X - Polynomial.C a
  have value : traitMap (k := K) (algebraMap K Ω a) b = PowerSeries.X := by
    change ((Polynomial.taylor (algebraMap K Ω a)
      ((Polynomial.X - Polynomial.C a).map (algebraMap K Ω)) : Polynomial Ω) : PowerSeries Ω) = _
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_sub,Polynomial.taylor_X,Polynomial.taylor_C]
    simp
  let v := (asIso (i.stalkMap y)).inv (g b)
  refine ⟨v,?_⟩
  rw [Scheme.stalkClosedPointTo_comp]
  have hv : i.stalkMap y v = g b := by
    exact ConcreteCategory.congr_hom (asIso (i.stalkMap y)).inv_hom_id (g b)
  change Irreducible ((Scheme.stalkClosedPointTo t) (i.stalkMap y v))
  rw [hv]
  have h := ConcreteCategory.congr_hom eq b
  exact (h.trans value) ▸ PowerSeries.irreducible_X

/-- The closed point of the translated trait lies over the specified
rational point of the affine parameter line. -/
theorem translatedTrait_closed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (a : K) : trait (k := K) (algebraMap K Ω a) (closedPoint (PowerSeries Ω)) = parameterClosedPoint K a := by
  rw [← traitClosedParameter_apply]
  change (traitClosedParameter ≫ trait (k := K) (algebraMap K Ω a)) default = _
  rw [traitClosedParameter_comp]
  apply PrimeSpectrum.ext
  change RingHom.ker (Polynomial.eval₂RingHom (algebraMap K Ω) (algebraMap K Ω a)) = _
  ext b
  change b.eval₂ (algebraMap K Ω) (algebraMap K Ω a) = 0 ↔ b.eval a = 0
  have h : algebraMap K Ω (b.eval a) = _ :=
    (by simpa only [RingHom.comp_id,Polynomial.eval₂_id] using
      Polynomial.hom_eval₂ b (RingHom.id K) (algebraMap K Ω) a :
      algebraMap K Ω (b.eval a) = b.eval₂ (algebraMap K Ω) (algebraMap K Ω a))
  rw [← h,map_eq_zero_iff _ (algebraMap K Ω).injective]

end DimensionGrowth.Katz
